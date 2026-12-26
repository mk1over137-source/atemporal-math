"""Rebuild and jointly replay all Fourier density estimator modules against the pinned Lean checkout."""
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import re
import shutil
import subprocess
import tomllib

root = Path(__file__).resolve().parent
logs = root / "verification"
logs.mkdir(exist_ok=True)
manifest = json.loads((root / "lake-manifest.json").read_text())
mods = tomllib.loads((root / "lakefile.toml").read_text())["lean_lib"][0]["roots"]
source_files = ["lakefile.toml", "lake-manifest.json", "lean-toolchain",
                "verify.py", "tools/Replay.lean", *(f"{m}.lean" for m in mods)]
env = dict(os.environ, LEAN_NUM_THREADS="4")
for key in ("LEAN_SYSROOT", "LEAN_PATH", "LEAN_SRC_PATH"):
    env.pop(key, None)
settings = ["-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-DmaxSynthPendingDepth=3"]


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(work, name, *args):
    path = logs / (name + ".log")
    with path.open("w") as f:
        result = subprocess.run(args, cwd=work, env=env, stdout=f, stderr=subprocess.STDOUT)
    text = path.read_text()
    check(result.returncode == 0 and not re.search(r"(?i)warning:|error:|panic", text),
          f"Review {path}")
    print(name, "OK", flush=True)
    return text


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decls(source):
    stack, names = [], []
    for line in source.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
            stack.pop()
        match = re.match(r"^(?:@\[.*?\] )?(?:(?:private|noncomputable|protected) )*"
                         r"(?:def|abbrev|theorem|lemma|structure|instance|inductive) ([\w.']+)", line)
        if match:
            names.append(".".join([*stack,match[1]]))
    check(names and len(set(names)) == len(names), f"Review declarations {names}")
    return names


check(sorted(mods) == sorted(p.stem for p in root.glob("*.lean")), "Check module list")
(logs / "SOURCES.sha256").unlink(missing_ok=True)
with TemporaryDirectory(prefix="estimator-replay-") as temp:
    work = Path(temp)
    pkgs = (root / ".lake/packages").resolve(strict=True)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(pkgs, target_is_directory=True)
    (work / "tools").mkdir()
    for f in source_files:
        shutil.copyfile(root / f, work / f)
    for pkg in manifest["packages"]:
        actual = subprocess.check_output(["git", "-C", pkgs / pkg["name"], "rev-parse", "HEAD"],
                                         text=True).strip()
        check(actual == pkg["rev"], f'Wrong checkout of {pkg["name"]}')
    check(any(p["name"] == "mathlib" and p["rev"] == "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
              for p in manifest["packages"]), "Wrong Mathlib pin")
    check("version 4.37.1," in run(work, "version", "lean", "--version"), "Wrong Lean pin")
    run(work, "build", "lake", "build", *mods)
    lint = "import Mathlib\n" + "".join(f"import {m}\n" for m in mods)
    all_names = []
    replay = run(work, "kernel", "lake", "env", "lean", *settings, "--run",
                 "tools/Replay.lean", *mods)
    check([line for line in replay.splitlines() if line.startswith("queued ")]
          == ["queued " + m for m in mods], "Incomplete kernel replay")
    check(re.search(rf"Replayed [1-9]\d* constants from {len(mods)} modules\.", replay),
          "Missing kernel summary")

    def audit_module(m):
        src = (work / (m + ".lean")).read_text()
        names = decls(src)
        audit = src + "\n" + "".join(f"#check @{d}\n#print axioms {d}\n" for d in names)
        (work / f"Audit{m}.lean").write_text(audit)
        result = run(work, "audit-" + m, "lake", "env", "lean", *settings, f"Audit{m}.lean")
        for d in names:
            line = re.search(rf"'(?:_private\.Audit{m}\.\d+\.)?{re.escape(d)}' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result)
            check(line, "Missing audit for " + d)
            used = {w.strip() for w in (line.group(1) or "").split(",")} - {""}
            check(used <= {"propext", "Classical.choice", "Quot.sound"}, f"{d}: {used}")
        return names

    with ThreadPoolExecutor(max_workers=3) as pool:
        for names in pool.map(audit_module, mods):
            all_names.extend(names)
    for m in mods:
        lint += f"#lint in {m}\n#lint only unusedArguments in {m}\n"
    check({"DensityEstimate.empirical_bound", "DensityEstimate.expected_discrepancy",
           "DensityEstimate.estimate_eq", "DensityEstimate.integrable_supError",
           "DensityEstimate.cutoff_error", "DensityEstimate.cutoff_sampling",
           "DensityEstimate.expected_zero_peak", "DensityEstimate.charFun_projection",
           "DensityEstimate.block_error", "DensityEstimate.paired_eq",
           "DensityEstimate.replace_finite", "DensityEstimate.replacement_bound",
           "DensityEstimate.approximation", "DensityEstimate.gaussdensity",
           "DensityEstimate.petal_trace", "DensityEstimate.grid_trace",
           "DensityEstimate.block_input", "DensityEstimate.leading_integral",
           "DensityEstimate.binAlpha_petal", "DensityEstimate.binAlpha_grid",
           "DensityEstimate.projection_variance", "DensityEstimate.timeVariance_gap",
           "DensityEstimate.risk_rate", "DensityEstimate.bin_variance",
           "DensityEstimate.density_rate", "LatticeLimit.eq_withDensity"} <= set(all_names), "Missing target")
    (work / "Style.lean").write_text(lint)
    result = run(work, "lint", "lake", "env", "lean", *settings, "Style.lean")
    check(result.count("All linting checks passed!") == 2 * len(mods), "Missing lint output")
    for f in source_files:
        check(digest(root / f) == digest(work / f), f"{f} changed during verification")
    (logs / "SOURCES.sha256").write_text("".join(
        f"{digest(work / f)}  {f}\n" for f in sorted(source_files)))
    print(f"Verified {len(all_names)} declarations across {len(mods)} modules.")
