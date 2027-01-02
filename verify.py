#!/usr/bin/env python3
"""Rebuild and audit the circular log gas proof in a fresh directory.

Mohan Kolli <https://orcid.org/0009-0008-0270-2045>
Copyright 2027 Mohan Kolli. Apache-2.0. Developed with OpenAI Codex.

Run from the source root with Python 3.11+ after downloading the Mathlib
cache. The check reads dependency objects only. Supply an absent directory
outside the source tree. Put STOP in it to stop launching new jobs.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
from datetime import datetime, timezone
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
REPORT = re.compile(r"'(\S+?)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
DECL = re.compile(r"^(?:@\[[^\]]*\] |private |noncomputable |protected )*"
                  r"(abbrev|def|theorem|lemma|instance|structure) ([^\s(:]+)")
ROOTS = ["Solution", "LeadingChecks", "Boundary", "Thermal.RateEntropyLaw"]
NAMESPACE = "Thermal.Stability.Rate.Leading."
MAIN = ["leading_term", "count_ceiling", "small_temperature_parameter",
        "count_obstruction", "critical_obstruction", "no_common_upper", "no_common_lower"]
TARGETS = [NAMESPACE + n for n in MAIN]
COMPILER = "6be762c4573d467cf3159beda61a8e74cc269a36"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"


def require(test, label):
    if not test:
        raise RuntimeError(str(label))


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def declarations(src):
    """Read the top-level named declarations and structure fields in this project."""
    ns = []
    struct = None
    for line in re.sub(r"/-.*?-/", "", src, flags=re.S).splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("section "):
            ns.append("")
        elif line.startswith("end "):
            ns.pop()
        if line and not line.startswith(" "):
            struct = None
        m = DECL.match(line)
        if m:
            # A _root_ declaration ignores the enclosing namespace.
            if m[2].startswith("_root_."):
                name = m[2].removeprefix("_root_.")
            else:
                name = ".".join(s for s in ns + [m[2]] if s)
            yield name
            if m[1] == "structure":
                struct = name
        if struct:
            k = re.match(r"^  ([^\s/]+) (?:[:(])", line)
            if k:
                yield struct + "." + k[1]


def filepath(mod):
    return Path(*mod.split(".")).with_suffix(".lean")


def sources(base):
    items = [*base.glob("*.lean"), *base.glob("Thermal/*.lean"), *base.glob("LogGas/*.lean")]
    result = {}
    for path in sorted(items):
        require(path.is_file() and not path.is_symlink(), path)
        module = ".".join(path.relative_to(base).with_suffix("").parts)
        text = path.read_text(encoding="utf-8")
        require(len(text.splitlines()) <= 10000, path)
        require(re.search(r"^module\n", text, re.M), path)
        result[module] = text
    return result


def commands(names):
    return "".join(f"\n#check @{n}\n#print axioms {n}\n" for n in names)


def with_lint(text, names):
    """Append the diagnostic commands without changing imports or proof text."""
    return text + commands(names) + "\n#lint\n#lint only unusedArguments\n"


def allowed_reports(log, count, label):
    reports = REPORT.findall(log)
    require(len(reports) == count, f"{label}: expected {count} reports, got {len(reports)}")
    for decl, atoms in reports:
        unsupported = {a.strip() for a in atoms.split(",") if a.strip()} - AXIOMS
        require(not unsupported, f"{decl}: extra axioms {unsupported}")


def audit_reports(log, text, names, module):
    """Account for each existing query and each added check, in source order."""
    expected = re.findall(r"^#print axioms (\S+)", text, re.M) + names
    allowed_reports(log, len(expected), module)
    prefix = re.compile(r"^_private\." + re.escape(module) + r"\.\d+\.")
    for (actual, _), want in zip(REPORT.findall(log), expected, strict=True):
        require(prefix.sub("", actual) == want, f"{module}: got {actual}, expected {want}")
    require(log.count("All linting checks passed!") == 2, f"lint failed on {module}")
    counts = re.findall(r"^-- Found 0 errors .* with (\d+) linters$", log, re.M)
    require(counts == ["14", "1"], f"{module}: unexpected linter counts {counts}")


def config_check(base):
    cfg = json.loads((base / "comparator.json").read_text())
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=LEGAL),
            "unexpected Comparator configuration")
    manifest = json.loads((base / "lake-manifest.json").read_text())
    pins = manifest["packages"]
    require(len(pins) == 9 and {p["name"]: p["rev"] for p in pins}["mathlib"] == MATHLIB,
            "unexpected manifest")
    lake = tomllib.loads((base / "lakefile.toml").read_text())
    require(lake["defaultTargets"] == ROOTS, "unexpected default targets")
    require(lake["leanOptions"] == dict(autoImplicit=False, relaxedAutoImplicit=False,
                                       maxSynthPendingDepth=3), "Lean options changed")
    require((base / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.1", "wrong pin")
    return pins


def inventory(base):
    entries = {}
    for line in (base / "SHA256SUMS").read_text().splitlines():
        fingerprint, rel = line.split("  ", 1)
        path = Path(rel)
        require(not path.is_absolute() and ".." not in path.parts and path not in entries, rel)
        require((base / path).resolve() == base / path and sha(base / path) == fingerprint, rel)
        entries[path] = fingerprint
    return entries


def graph_check(texts):
    require(len(texts) == 773, "source count")
    graph = {}
    for module, src in texts.items():
        deps = set(re.findall(r"^public import ([\w.]+)$", src, re.M))
        if module == "Challenge":
            require(deps == {"Mathlib"} and src.count("by sorry") == 7, "specification")
            require(len(src.encode()) < 32768 and len(src.splitlines()) <= 300, "oversized challenge")
            require([n for n in declarations(src) if n in TARGETS] == TARGETS, "challenge names")
            continue
        require(not re.search(r"\b(sorry|sorryAx|admit|native_decide|unsafe|axiom|set_option)\b",
                              re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)), module)
        graph[module] = {d for d in deps if d.split(".")[0] != "Mathlib"}
        require(graph[module] <= texts.keys() and "Challenge" not in graph[module], module)
    reach = set(ROOTS)
    while more := set.union(*(graph[m] for m in reach)) - reach:
        reach |= more
    require(reach == set(graph), "unreached proof file")
    names = [n for m in graph for n in declarations(texts[m])]
    require(len(set(names)) == len(names) == 3811, "declaration count")
    require(all(n in names for n in TARGETS), "solution declarations")
    return graph


# Lean 4.37.1, Lake/CLI/Check.lean, primitiveTargets and builtinTargets.
# Use the same constants and bundled library, on this project's trusted build.
PRIMITIVES = (
    "Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land "
    "Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce "
    "Nat String String.mk Char optParam autoParam semiOutParam outParam"
).split()
LEGAL = ["propext", "Quot.sound", "Classical.choice"]
EXPORT = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *TARGETS, *LEGAL, *PRIMITIVES]


def exported_check():
    """Use the pinned Lake library on the original exports. This is a local diagnostic."""
    program = """import Lake.Check.Compare
import Lake.Check.Axioms

def main : IO Unit := do
  let spec ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk "Challenge.ndjson" .read)
  let proof ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk "Solution.ndjson" .read)
  let names := (NAMES : Array String).map String.toName
  let axioms := (AXIOMS : Array String).map String.toName
  let primitives := (BASICS : Array String).map String.toName
  IO.ofExcept <| Lake.Check.compareAt spec proof (names ++ axioms) #[] primitives
  IO.ofExcept <| Lake.Check.checkAxioms proof names #[] axioms
  IO.println "PASS exported comparison and axiom check"
"""
    for label, values in [("NAMES", TARGETS), ("AXIOMS", LEGAL), ("BASICS", PRIMITIVES)]:
        program = program.replace(label, "#" + json.dumps(values))
    return program


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--packages", type=Path, default=Path(".lake/packages"))
    args = parser.parse_args()
    require(1 <= args.jobs <= 8 and sys.version_info >= (3, 11), "Python 3.11+, 1 to 8 jobs")
    base = Path(__file__).resolve().parent
    out = args.output.resolve()
    require(not out.is_relative_to(base) and not out.exists(), "use an absent directory outside the project")
    pins = config_check(base)
    entries = inventory(base)
    texts = sources(base)
    require({filepath(m) for m in texts} == {p for p in entries if p.suffix == ".lean"},
            "source inventory")
    graph = graph_check(texts)
    out.mkdir(parents=True)
    objects, logs, tmp, diag = (out / f for f in ("objects", "logs", "tmp", "diagnostics"))
    for d in (objects, logs, tmp, diag):
        d.mkdir()
    for d in (objects, diag):
        for folder in ("Thermal", "LogGas"):
            (d / folder).mkdir()

    def progress(msg):
        line = f"{timestamp()} {msg}"
        print(line, flush=True)
        with (out / "progress.log").open("a") as log:
            print(line, file=log)

    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN_")}
    env.update(TMPDIR=str(tmp), GIT_OPTIONAL_LOCKS="0", LEAN_NUM_THREADS="2",
               ELAN_TOOLCHAIN="leanprover/lean4:v4.37.1")
    require("LEAN_VERIFY_CACHE" not in env, "verification cache")

    def check(label, cmd, cwd=base):
        if (out / "STOP").exists():
            raise RuntimeError("stop requested")
        item = logs / label
        with item.open("xb") as log:
            code = subprocess.run(cmd, cwd=cwd, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
        require(code == 0, f"{label} exited {code}. Inspect {item}")
        return item.read_text()

    progress("Checking compiler, input hashes and external revisions")
    libs = []
    for p in pins:
        name = p["name"]
        pkg = (args.packages / name).resolve(strict=True)
        git = ["git", "-C", pkg]
        require(check(f"pin-{name}", git + ["rev-parse", "HEAD"]).strip() == p["rev"], name)
        require(not check(f"dirty-{name}", git + ["status", "--porcelain", "--untracked-files=no"]),
                f"modified dependency {name}")
        path = (pkg / ".lake/build/lib/lean").resolve()
        if name == "mathlib":
            require((pkg / "lean-toolchain").read_bytes() == (base / "lean-toolchain").read_bytes(),
                    "Mathlib compiler mismatch")
        if path.is_dir():
            require(not any((path / d).exists() for d in ["Thermal", "LogGas", "Challenge.olean",
                                                          "Solution.olean", "LeadingChecks.olean",
                                                          "Boundary.olean"]), f"local files in {name}")
            libs.append(path)
        else:
            require(name == "Cli", f"dependency build missing for {name}")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [objects, *libs]))
    toolchain = Path(check("prefix", ["lean", "--print-prefix"]).strip())
    lean = toolchain / "bin/lean"
    checker = toolchain / "bin/leanchecker"
    version = check("compiler", [lean, "--version"])
    require("version 4.37.1," in version and COMPILER in version, version)
    progress(version.strip())
    common = [lean, "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
              "-DmaxSynthPendingDepth=3"]
    strict = [*common, "-DwarningAsError=true"]
    # Compile the specification separately. Its deliberate holes must be the only warnings.
    spec_log = check("specification", [*common, "Challenge.lean"])
    warnings = re.findall(r"^Challenge.lean:\d+:\d+: warning: declaration uses .sorry.$", spec_log, re.M)
    require(len(warnings) == 7 and len(spec_log.strip().splitlines()) == 7, "unexpected challenge output")
    progress("Statement-only Challenge elaborated with seven expected comparison placeholders")

    def compile_module(module):
        rel = filepath(module)
        require(sha(base / rel) == entries[rel], rel)
        dest = objects / rel
        result = check("build-" + module, [*strict, "-o", dest.with_suffix(".olean"),
                                          "-i", dest.with_suffix(".ilean"), rel])
        prints = re.findall(r"^#print axioms (\S+)", texts[module], re.M)
        allowed_reports(result, len(prints), module)
        require(not REPORT.sub("", result).strip(), f"unexpected messages in {module}")
        for suffix in (".olean", ".olean.private", ".olean.server", ".ilean"):
            require(dest.with_suffix(suffix).is_file(), (module, suffix))
        kernel = check("kernel-" + module, [checker, "--verbose", module])
        require(kernel.strip() == "replaying " + module, kernel[:400])
        return module

    def audit(module):
        rel = filepath(module)
        names = list(declarations(texts[module]))
        (diag / rel).write_text(with_lint(texts[module], names))
        answer = check("diagnostics-" + module, [*strict, rel], diag)
        audit_reports(answer, texts[module], names, module)
        return module

    def schedule(label, action, dependencies):
        todo = TopologicalSorter(dependencies)
        todo.prepare()
        ready, running = [], {}
        done = 0
        with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while todo.is_active():
                ready.extend(sorted(todo.get_ready()))
                while ready and len(running) < args.jobs:
                    module = ready.pop()
                    running[pool.submit(action, module)] = module
                finished, _ = cf.wait(running, return_when=cf.FIRST_COMPLETED)
                for task in finished:
                    module = running.pop(task)
                    require(task.result() == module, module)
                    todo.done(module)
                    done += 1
                    progress(f"{label} {done}/{len(dependencies)} {module}")

    schedule("compile+kernel", compile_module, graph)

    # Compare printed types and definition bodies from two disjoint environments.
    # These local comparisons are separate from the hosted Comparator workflow.
    symbols = list(declarations(texts["Challenge"]))
    definitions = [n for n in symbols if n not in TARGETS]
    require(len(symbols) == 41 and len(definitions) == 34, "unexpected specification size")
    script = "set_option pp.all true\n"
    script += "".join("#check @" + n + "\n" for n in symbols)
    script += "".join("#print " + n + "\n" for n in definitions)
    observed = {}
    # Use a separate object path for the specification. Never put it on a proof search path.
    spec = out / "spec"
    spec.mkdir()
    challenge = spec / "Challenge.olean"
    spec_build = check("spec-object", [*common, "-o", challenge, "Challenge.lean"])
    require(spec_build == spec_log, "challenge diagnostics changed")
    proof_path = env["LEAN_PATH"]
    for scope, objects_dir in (("Challenge", spec), ("Solution", objects)):
        env["LEAN_PATH"] = os.pathsep.join(map(str, [objects_dir, *libs]))
        query = diag / f"Show{scope}.lean"
        query.write_text("import Mathlib\nimport " + scope + "\n" + script)
        observed[scope] = check("surface-" + scope, [*strict, query.name], diag)
    env["LEAN_PATH"] = proof_path
    require(observed["Challenge"] == observed["Solution"],
            "printed statement or definition mismatch")
    progress("Matched 41 types and 34 supporting declarations verbatim")

    # Check the structural equality required by Lake, without rewriting any expressions.
    compare = out / "exports"
    compare.mkdir()
    require(not (objects / "Challenge.olean").exists(), "statement on proof path")
    for scope, objects_dir in (("Challenge", spec), ("Solution", objects)):
        if (out / "STOP").exists():
            raise RuntimeError("stop requested")
        dest = compare / (scope + ".ndjson")
        export_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, [objects_dir, *libs])))
        with dest.open("xb") as data, (logs / ("export-" + scope)).open("xb") as err:
            proc = subprocess.run([toolchain / "bin/leanexport", scope, "--", *EXPORT],
                                  env=export_env, cwd=compare, stdout=data, stderr=err)
        require(proc.returncode == 0, "export failed for " + scope)
        with dest.open("rb") as data:
            require(json.loads(data.readline())["meta"]["lean"]["githash"] == COMPILER,
                    "unexpected compiler in " + scope)
        progress("Exported " + scope)
    (compare / "CompareLocal.lean").write_text(exported_check())
    result = check("compare", [*strict, "--run", "CompareLocal.lean"], compare)
    require(result.strip() == "PASS exported comparison and axiom check", "Lake comparison")
    progress("Matched exported declarations and checked the seven proofs' axioms")

    roots = ["upper_input", "trial_input", "from_width", "fixed_of_compact", "moving_of_compact",
             "leading_term", "count_obstruction", "critical_obstruction", "count_ceiling",
             "small_temperature_parameter", "no_common_upper", "no_common_lower"]
    query = diag / "Endpoints.lean"
    query.write_text("import LeadingChecks\n" + commands(NAMESPACE + r for r in roots))
    endpoint_log = check("endpoints", [*strict, query.name], diag)
    allowed_reports(endpoint_log, 12, "endpoints")
    require([n for n, _ in REPORT.findall(endpoint_log)] == [NAMESPACE + r for r in roots],
            "endpoint discrepancy")
    progress("Checked 12 full endpoint types and transitive axioms")
    audit_graph = {m: set() for m in graph}
    schedule("audit+lint", audit, audit_graph)
    require(entries == inventory(base), "source changed during the checks")
    progress("PASS 772 proof-side modules, 3811 named declarations and fields, 12 endpoint reports")
    progress("The seven specification placeholders are outside the proof. Run the hosted check separately.")


if __name__ == "__main__":
    run()
