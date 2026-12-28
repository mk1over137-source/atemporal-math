"""Strict FCC v21 reproduction. From lean/ run

    lake env python3 -IB ../checks/drivers/verify_lean.py --lint

Both lint passes, frozen checks, declaration audit and all replays are mandatory.
Only --resume enables local compilation checkpoints. See checks/REPRODUCTION.md.
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import errno
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import tomllib

DRIVERS = Path(__file__).resolve().parent
sys.path[:0] = [str(DRIVERS), str(DRIVERS.parent)]
from lean_quality import BANNED, MemoryGate, code, pinned_paths
from resume import Checkpoints, file_hash, sha, tree_hash
from signatures import ENDPOINTS, emit

TOOLCHAIN = "leanprover/lean4:v4.37.1"
MATHLIB = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
MANIFEST = "868894fc86beb3677cdfb024b682e23e0850f11753c90d3161f1556a4d74765a"
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")
IMPORT = re.compile(r"^(?:public )?import (?:all )?([\w.]+)[ \t]*$", re.M)
PRESSURE = re.compile(r"too many open files|file table overflow|\b(?:ENFILE|EMFILE)\b|"
                      r"\berrno[ :=]+(?:23|24)\b", re.I)
LINT = b"\n#lint\n#lint only unusedArguments\n"
FLAGS = ["-j2", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
AUDIT = "AuditDeclarations.lean"
NMODULES = 645


def retry(action):
    """Retry only explicit host file table or process descriptor exhaustion."""
    for delay in (1, 2, 4, 8, 16, 30, 0):
        try:
            return action()
        except OSError as exc:
            if not delay or exc.errno not in (errno.ENFILE, errno.EMFILE):
                raise
        except subprocess.CalledProcessError as exc:
            if not delay or not PRESSURE.search(f"{exc.stdout}\n{exc.stderr}"):
                raise
        print(f"Open-file exhaustion, retrying in {delay}s", file=sys.stderr, flush=True)
        time.sleep(delay)


def source_path(name):
    if not MODULE.fullmatch(name):
        raise ValueError(f"Invalid Lean module name {name!r}")
    return Path(*name.split(".")).with_suffix(".lean")


def configuration(root):
    raw = {n: (root / n).read_bytes() for n in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")}
    if raw["lean-toolchain"].decode().strip() != TOOLCHAIN or sha(raw["lake-manifest.json"]) != MANIFEST:
        raise ValueError("Expected v21 Lean toolchain and frozen dependency manifest")
    config = tomllib.loads(raw["lakefile.toml"].decode())
    required, = config["require"]
    if (required["name"], required["rev"]) != ("mathlib", MATHLIB):
        raise ValueError("Expected the pinned Mathlib requirement")
    library, = config["lean_lib"]
    modules = library["roots"]
    if len(modules) != NMODULES or len(set(modules)) != NMODULES:
        raise ValueError(f"Expected {NMODULES} distinct Lake roots")
    return raw, modules


def load_sources(root):
    _, modules = configuration(root)
    expected = {source_path(m) for m in modules}
    found = set()

    def fail(exc):
        raise exc

    for base, dirs, names in os.walk(root, onerror=fail):
        folder = Path(base)
        if folder == root:
            dirs[:] = [d for d in dirs if d not in {".lake", ".git"}]
        for name in dirs + names:
            if (folder / name).is_symlink():
                raise ValueError(f"Unexpected symlink in proof sources {folder / name}")
        found.update((folder / f).relative_to(root) for f in names if f.endswith(".lean"))
    if expected != found:
        raise ValueError(f"Lake roots differ from sources. Missing {sorted(expected - found)}, "
                         f"unexpected {sorted(found - expected)}")
    return {m: (root / source_path(m)).read_bytes() for m in modules}


def dependencies(files):
    deps = {}
    for name, data in files.items():
        clean = code(data.decode("utf-8"))
        if hit := BANNED.search(clean):
            raise ValueError(f"Unexpected proof token in {name}: {hit[0]}")
        imports = IMPORT.findall(clean)
        if (len(imports) != len(re.findall(r"\bimport\b", clean)) or
                any(not MODULE.fullmatch(m) for m in imports)):
            raise ValueError(f"Unrecognized import syntax in {name}")
        deps[name] = {m for m in imports if m.split(".")[0] != "Mathlib"}
        if unknown := deps[name] - files.keys():
            raise ValueError(f"Unexpected imports in {name}: {sorted(unknown)}")
    return deps


def pinned_libraries(root, version, raw):
    revision, libraries = pinned_paths(root, version)
    if revision != MATHLIB:
        raise ValueError("Wrong Mathlib revision")
    # Only libraries from the extracted package's own manifest are admitted.
    packages = (root / ".lake/packages").resolve()
    pins = {p["name"]: p["rev"] for p in json.loads(raw["lake-manifest.json"])["packages"]}
    allowed = {packages / name / ".lake/build/lib/lean" for name in pins}
    if any(Path(p) not in allowed for p in libraries):
        raise ValueError("Unexpected dependency library. Use lake env in the extracted lean/ directory")
    for name, expected in pins.items():
        checkout = packages / name

        def git(*args):
            return subprocess.check_output(["git", "-C", str(checkout), *args], text=True).strip()

        if checkout.is_symlink() or git("rev-parse", "HEAD") != expected:
            raise ValueError(f"Wrong dependency checkout for {name}")
        if git("status", "--porcelain", "--untracked-files=no"):
            raise ValueError(f"Tracked dependency changes in {name}")
    # Cli can be present in LEAN_PATH without any compiled output.
    return [p for p in dict.fromkeys(libraries) if Path(p).is_dir()]


def ordered_jobs(graph, jobs, action):
    """Submit at most jobs unfinished tasks, so a failure stops further launches."""
    scheduler = TopologicalSorter(graph)
    scheduler.prepare()
    active, order, ready = {}, [], []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while scheduler.is_active():
            ready.extend(scheduler.get_ready())
            while ready and len(active) < jobs:
                name = ready.pop(0)
                active[pool.submit(action, name)] = name
            for job in wait(active, return_when=FIRST_COMPLETED).done:
                print(job.result(), flush=True)
                name = active.pop(job)
                order.append(name)
                scheduler.done(name)
    return order


def check_lint(name, report):
    passed = re.findall(r"^-- All linting checks passed!$", report, re.M)
    if len(passed) != 2 or re.search(r"\b(?:warning:|error:|sorryAx\b)", report):
        raise RuntimeError(f"Expected both clean lint passes for {name}\n{report}")


def check_axioms(result, names):
    rows = re.findall(r"^'(.+)' (?:depends on axioms: \[([^\]]+)\]|"
                      r"does not depend on any axioms)$", result, re.M)
    actual = {}
    for name, dependencies in rows:
        axioms = set(dependencies.split(", ")) if dependencies else set()
        if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"Unexpected axioms for {name}: {axioms}")
        name = name.replace("«", "").replace("»", "")
        actual[name] = actual.get(name, 0) + 1
    for name in names:
        if actual.get(name) != 1:
            raise RuntimeError(f"Expected one axiom report for {name}")
    return len(rows)


def verify(root, work, jobs, resume):
    raw, _ = configuration(root)
    files = retry(lambda: load_sources(root))
    deps = dependencies(files)
    statements = emit(root, files)
    audit = (DRIVERS / AUDIT).read_bytes()
    # Resolve once under lake env. Running an elan shim in a new temporary
    # directory could select the user's default toolchain instead.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()).resolve()
    lean = str(prefix / "bin/lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    paths = retry(lambda: pinned_libraries(root, version, raw))
    print(version, flush=True)
    for item, data in sorted(raw.items()):
        print("Configuration", item, sha(data), flush=True)
    print("Signature file", sha(statements.encode()), flush=True)
    print("Lint suffix", sha(LINT), flush=True)
    print("Compiler options", " ".join(FLAGS), flush=True)
    print("Mathlib revision", MATHLIB, flush=True)
    label = "Checkpoint build" if resume else "Clean build"
    print(f"{label} of {len(files)} modules with {jobs} workers, lint=True", flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *paths]), LEAN_NUM_THREADS="1")
    gate = MemoryGate()

    def run(*args):
        cmd = [lean, *args]

        def once():
            with gate:
                return subprocess.run(cmd, cwd=work, env=env, text=True, encoding="utf-8",
                                      capture_output=True, check=True)
        try:
            proc = retry(once)
        except subprocess.CalledProcessError as exc:
            raise RuntimeError(f"{cmd} failed\n{exc.stdout}{exc.stderr}") from exc
        return proc.stdout + proc.stderr

    def context():
        print("Hashing the toolchain and prebuilt dependencies for resume", file=sys.stderr, flush=True)
        scripts = [DRIVERS / name for name in ("verify_lean.py", "resume.py", "lean_quality.py", AUDIT)]
        scripts.append(DRIVERS.parent / "signatures.py")
        return dict(version=version, flags=FLAGS, lint=sha(LINT), checks=sha(statements.encode()),
                    project={k: sha(v) for k, v in raw.items()}, sources={m: sha(b) for m, b in files.items()},
                    drivers={path.name: file_hash(path) for path in scripts},
                    libraries=[[str(p), tree_hash(Path(p))] for p in [prefix, *paths]])

    initial = context() if resume else None
    store = Checkpoints(resume, initial) if resume else None
    records = {}

    def compile_one(name):
        data = files[name]
        src = source_path(name)
        obj = src.with_suffix(".olean")
        target = work / src
        target.parent.mkdir(parents=True, exist_ok=True)
        retry(lambda: target.write_bytes(data + LINT))

        def compile_module():
            result = run(*FLAGS, "-o", str(obj), str(src))
            if not (work / obj).is_file() or not (work / obj).stat().st_size:
                raise RuntimeError(f"Missing compiler output for {name}")
            return result

        restored = False
        if store:
            keys = {other: records[other] for other in deps[name]}
            records[name], restored = store.compile(name, target, keys, compile_module,
                                                    lambda text: check_lint(name, text))
        else:
            check_lint(name, compile_module())
        digest = sha(data)
        if restored:
            return f"Restored {name} {digest}\nRestored lint report {name} {digest}"
        return f"Compiled {name} {digest}\nLinted {name} {digest}"

    order = ordered_jobs(deps, jobs, compile_one)
    if len(order) != len(files):
        raise RuntimeError("Incomplete build")
    print(f"Default and unused-argument linters passed for {len(order)} modules.", flush=True)
    (work / "CheckTargets.lean").write_bytes(statements.encode())
    checks = run(*FLAGS, "CheckTargets.lean")
    expected = re.findall(r"^#print axioms (\S+)$", statements, re.M)
    if check_axioms(checks, expected) != len(expected):
        raise RuntimeError("Unexpected number of public axiom reports")
    print(checks, end="", flush=True)
    (work / AUDIT).write_bytes(audit)
    result = run("-j2", "-DwarningAsError=true", "--run", AUDIT, *order)
    summary = re.fullmatch(r"Axiom audit passed for ([1-9]\d*) declarations, "
                           r"([1-9]\d*) of them theorems in the source\.",
                           result.strip().split("\n")[-1])
    if not summary or check_axioms(result, ENDPOINTS) != int(summary[2]):
        raise RuntimeError("Incomplete declaration audit\n" + result[-500:])
    print(result, end="", flush=True)

    def replay(name):
        path = f"Replay_{name.replace('.', '_')}.lean"
        source = ("import LeanChecker\n"
                  f'#eval replayFromImports `{name} *> IO.println "replayed {name}"\n')
        retry(lambda: (work / path).write_bytes(source.encode()))
        report = run(*FLAGS, path)
        if report.strip() != f"replayed {name}":
            raise RuntimeError(f"Incomplete kernel replay for {name}\n{report}")
        return report.strip()

    replayed = ordered_jobs(dict.fromkeys(order, ()), jobs, replay)
    if set(replayed) != set(files):
        raise RuntimeError("Incomplete replay")
    if (files != retry(lambda: load_sources(root)) or configuration(root)[0] != raw or
            emit(root, files) != statements or (DRIVERS / AUDIT).read_bytes() != audit or
            retry(lambda: pinned_libraries(root, version, raw)) != paths):
        raise ValueError("Verification inputs changed during this run")
    if resume and initial != context():
        raise ValueError("Toolchain or dependency bytes changed during the checkpoint run")
    print(f"Kernel replay passed for {len(order)} modules.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lint", action="store_true", help="compatibility option, both lints always run")
    parser.add_argument("--resume", type=Path, metavar="DIR", help="enable checked local compilation checkpoints")
    parser.add_argument("--jobs", type=int, default=os.environ.get("LEAN_JOBS", "1"), choices=(1, 2, 3, 4))
    args = parser.parse_args()
    if args.jobs not in (1, 2, 3, 4):
        parser.error("LEAN_JOBS must be 1, 2, 3 or 4")
    root = Path.cwd()
    resume = args.resume.resolve() if args.resume else None
    if resume and resume.is_relative_to(root):
        parser.error("Keep compilation checkpoints outside lean/")
    with tempfile.TemporaryDirectory(prefix="fcc21-") as temp:
        verify(root, Path(temp).resolve(), args.jobs, resume)


if __name__ == "__main__":
    main()
