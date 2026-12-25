"""Run from the lean/ directory with lake env python3 -I -B ../verify_lean.py."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor

root = Path.cwd()
config = tomllib.loads(Path("lakefile.toml").read_text())
modules = config["lean_lib"][0]["roots"]
files = {p.stem: p.read_text() for p in root.glob("*.lean")}
if sorted(modules) != sorted(files):
    raise SystemExit("Proof modules and Lake roots differ")
release = Path("lean-toolchain").read_text().strip().split(":v")[-1]
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if f"version {release}," not in version:
    raise SystemExit("Wrong Lean version")
print(version, flush=True)
# The compiled Mathlib has to come from an unchanged checkout of the pinned commit.
pin = config["require"][0]["rev"]
paths = [p for p in dict.fromkeys(Path(s).resolve() for s in os.environ["LEAN_PATH"].split(os.pathsep) if s)
         if p not in {root, root/".lake/build/lib/lean"}]
found = [p for p in paths if (p/"Mathlib.olean").is_file()]
if len(found) != 1:
    raise SystemExit("Expected one compiled Mathlib on LEAN_PATH")
git = ["git", "-C", str(found[0].parents[3])]
if subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip() != pin:
    raise SystemExit("Mathlib is not at the pinned commit")
if subprocess.check_output([*git, "status", "--porcelain", "--untracked-files=no"], text=True).strip():
    raise SystemExit("The Mathlib checkout has been changed")
print("Mathlib revision", pin)
deps = {}
for m in modules:
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|set_option)\b", files[m]):
        raise SystemExit(f"Unexpected proof token in {m}")
    deps[m] = set(re.findall(r"^import (\w+)", files[m], re.M)) - {"Mathlib"}
# Each Lean process runs two threads.
jobs = int(os.environ.get("LEAN_JOBS", max(1, (os.cpu_count() or 2)//2)))
flags = ["lean", "-j2", "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
with tempfile.TemporaryDirectory(prefix="proof-") as temp, ThreadPoolExecutor(jobs) as pool:
    work = Path(temp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *map(str, paths)]))

    def run(cmd):
        proc = subprocess.run(cmd, cwd=work, env=env, text=True, capture_output=True)
        if proc.returncode:
            raise RuntimeError(f"{cmd} failed\n{proc.stdout}{proc.stderr}")
        return proc.stdout + proc.stderr

    def compile_one(m):
        data = files[m].encode()
        (work/f"{m}.lean").write_bytes(data)
        run([*flags, "-o", f"{m}.olean", f"{m}.lean"])
        return f"Compiled {m} {hashlib.sha256(data).hexdigest()}"

    order = []
    while len(order) < len(modules):
        ready = sorted(m for m in modules if m not in order and deps[m] <= set(order))
        if not ready:
            raise RuntimeError("Unresolved Lean dependencies")
        for line in pool.map(compile_one, ready):
            print(line, flush=True)
        order.extend(ready)
    # Lean lists the declarations of the compiled modules itself, private ones included.
    driver = "AuditDeclarations.lean"
    (work/driver).write_bytes(Path(__file__).with_name(driver).read_bytes())
    result = run(["lean", "-j2", "--run", driver, *order])
    if not re.search(r"^Axiom audit passed for [1-9]\d* declarations, [1-9]\d* of them theorems in the source\.$",
                     result, re.M):
        raise RuntimeError(f"Incomplete axiom audit\n{result}")
    print(result, end="", flush=True)

    # The same routine as the LeanChecker command, on the exact modules just built.
    def replay(m):
        name = f"Replay_{m}.lean"
        (work/name).write_text("import LeanChecker\n"
                               f'#eval replayFromImports `{m} *> IO.println "replayed {m}"\n')
        report = run(["lean", "-j2", "-DwarningAsError=true", name])
        if report.split() != ["replayed", m]:
            raise RuntimeError(f"Incomplete kernel replay for {m}\n{report}")
        return report

    for report in pool.map(replay, order):
        print(report, end="", flush=True)
    print(f"Kernel replay passed for {len(order)} modules.")
