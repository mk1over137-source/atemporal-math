"""Rebuild against the pinned .lake/packages and log checks in verification/."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PACKAGES = (ROOT / ".lake/packages").resolve(strict=True)
LOGS = ROOT / "verification"
PIN = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
# Namespace and required public targets for each module.
MODULES = {
    "JonesOrder": ("JonesOrder", {"decouple", "decouple_product"}),
    "JonesDyadic": ("JonesDyadic", {"sparse_bound"}),
    "JonesFejer": ("JonesFejer", {"joint_le", "log_sq_rate"}),
    "JonesDecay": ("JonesBounds", {"conditional_le"}),
    "JonesCost": ("JonesBounds", {"cost_le"}),
    "JonesWindows": ("JonesBounds", {"window_bound"}),
    "JonesPath": ("JonesBounds", {"path_det", "path_det_sharp", "path_iff_bound"}),
    "JonesTrials": ("JonesBounds", {"switches_history"}),
    "JonesSurvive": ("JonesBounds", {"survive"}),
    "JonesSampling": ("JonesBounds", {"minor_history", "balanced", "minor_iff_switches"}),
    "JonesBounds": ("JonesBounds", {"Selection", "bias_le", "prescribed_le"}),
    "JonesSearch": ("JonesBounds", {"score_trials", "score_path", "prescribed_of_scores"}),
}
SOURCES = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py",
           *(f"{module}.lean" for module in MODULES)]
LEAN = ["lake", "env", "lean", "-j2", "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"]
ENV = dict(os.environ, LEAN_NUM_THREADS="3")
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
    ENV.pop(key, None)


def verify(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(work, name, *command, append=False):
    log = LOGS / f"{name}.log"
    with log.open("ab" if append else "wb") as out:
        start = out.tell()
        status = subprocess.run(command, cwd=work, env=ENV, stdout=out, stderr=subprocess.STDOUT)
    verify(status.returncode == 0, f"{' '.join(command)} failed. See {log}")
    result = log.read_bytes()[start:].decode()
    verify(result.strip() and "warning:" not in result, f"Review output in {log}")
    print(name, result.splitlines()[-1], flush=True)
    return result


def check_pins(work):
    version = run(work, "toolchain", "lean", "--version")
    verify("version 4.37.1," in version, version)
    packages = json.loads((work / "lake-manifest.json").read_text())["packages"]
    verify(any(dep["name"] == "mathlib" for dep in packages), "Missing Mathlib dependency")
    for dep in packages:
        checkout = PACKAGES / dep["name"]
        actual = subprocess.check_output(
            ["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        verify(actual == dep["rev"], "Wrong checkout " + dep["name"])
        if dep["name"] == "mathlib":
            verify(actual == PIN, "Wrong Mathlib revision")
            verify((checkout / "lean-toolchain").read_text().strip() ==
                   (work / "lean-toolchain").read_text().strip(), "Mismatched Lean versions")


def declarations(module, source):
    namespace, required = MODULES[module]
    public, private = [], []
    for visibility, name in re.findall(
            r"^(private )?(?:noncomputable )?(?:def|abbrev|theorem|lemma|structure) ([\w']+)",
            source, re.MULTILINE):
        (private if visibility else public).append(name)
    verify(public and required <= set(public), f"{module} missing targets {required - set(public)}")
    return ([f"{namespace}.{name}" for name in public],
            [f"{namespace}.{name}" for name in private])


def audit(work, filename, header, names, private=False):
    # Audit exports from fresh oleans. Private names require a same-source
    # driver with the original imports, followed by the check commands.
    commands = "".join(f"#check @{name}\n#print axioms {name}\n" for name in names)
    (work / filename).write_text(header + "\n" + commands)
    result = run(work, "audit", *LEAN, filename, append=private)
    prefix = rf"_private\.{Path(filename).stem}\.\d+\." if private else ""
    for name in names:
        verify(re.search(rf"^@?{re.escape(name)}\s*:", result, re.MULTILINE),
               f"Missing signature for {name}")
        line = re.search(rf"^'{prefix}{re.escape(name)}' (?:depends on axioms: \[([^\]]*)\]"
                         r"|does not depend on any axioms)$", result, re.MULTILINE)
        verify(line, f"Missing axiom audit for {name}")
        axioms = set((line.group(1) or "").split(", ")) - {""}
        verify(axioms <= {"propext", "Classical.choice", "Quot.sound"}, f"{name}: {axioms}")


def lint(work, module, source, count, append):
    filename = f"Style{module}.lean"
    (work / filename).write_text("import Mathlib\n" + source + "\n#lint\n#lint only unusedArguments\n")
    result = run(work, "lint", *LEAN, filename, append=append)
    verify(result.count("All linting checks passed!") == 2, f"Incomplete lints for {module}")
    # Fail if the source scanner overlooked any user declaration.
    counts = re.findall(r"Found 0 errors in (\d+) declarations?", result)
    verify(counts == [str(count)] * 2, f"{module}: expected {count} declarations, lint saw {counts}")


def main():
    LOGS.mkdir(exist_ok=True)
    hashes = LOGS / "SOURCES.sha256"
    hashes.unlink(missing_ok=True)
    with tempfile.TemporaryDirectory(prefix="jones-bounds-") as folder:
        work = Path(folder)
        for path in SOURCES:
            shutil.copyfile(ROOT / path, work / path)
        (work / ".lake").mkdir()
        (work / ".lake/packages").symlink_to(PACKAGES, target_is_directory=True)
        check_pins(work)
        run(work, "build", "lake", "build", *MODULES)
        replay = run(work, "kernel", "lake", "env", "leanchecker", "--verbose", *MODULES)
        verify(sorted(replay.splitlines()) == sorted(f"replaying {m}" for m in MODULES),
               "Incomplete kernel replay")
        sources = {m: (work / f"{m}.lean").read_text() for m in MODULES}
        names = {m: declarations(m, source) for m, source in sources.items()}
        exported = [name for public, _ in names.values() for name in public]
        imports = "\n".join(f"import {m}" for m in MODULES)
        audit(work, "Audit.lean", imports, exported)
        total = len(exported)
        for index, (module, (public, private)) in enumerate(names.items()):
            if private:
                audit(work, f"Audit{module}.lean", sources[module], private, private=True)
                total += len(private)
            lint(work, module, sources[module], len(public) + len(private), append=index > 0)
        for path in SOURCES:
            verify(digest(ROOT / path) == digest(work / path), f"Source changed during build: {path}")
        hashes.write_text("".join(f"{digest(work / path)}  {path}\n" for path in sorted(SOURCES)))
        print(f"Verified {total} declarations in {len(MODULES)} modules from fresh project outputs.")


if __name__ == "__main__":
    main()
