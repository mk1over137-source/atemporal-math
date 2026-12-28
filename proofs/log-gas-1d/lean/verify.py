"""Replay all project modules from fresh output. Requires populated .lake/packages."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
PKGS = (ROOT / ".lake/packages").resolve(strict=True)
OUT = Path(sys.argv[1] if len(sys.argv) > 1 else "verification").resolve()
OUT.mkdir(exist_ok=True, parents=True)
env = dict(os.environ, LEAN_NUM_THREADS="3")
env.pop("LEAN_PATH", None)
env.pop("LEAN_SRC_PATH", None)
env.pop("LEAN_SYSROOT", None)

def require(test, msg):
    if not test:
        raise RuntimeError(msg)

def run(args, log, work):
    with (OUT / log).open("w") as f:
        subprocess.run(args, cwd=work, env=env, stdout=f, stderr=subprocess.STDOUT, check=True)
    return (OUT / log).read_text()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def modules(prefix):
    return sorted([Path(prefix + ".lean")] + [p.relative_to(ROOT)
        for p in (ROOT / prefix).glob("*.lean")])

new = modules("Thermal")
libraries = {"Thermal": new, "LogGas": modules("LogGas")}
paths = new + libraries["LogGas"] + list(map(Path, [
    "lean-toolchain", "lake-manifest.json", "lakefile.toml", "audit.py",
    "lean_quality.py", "lint.py", "verify.py"]))
with tempfile.TemporaryDirectory(prefix="thermal-proof-") as folder:
    work = Path(folder)
    for path in paths:
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / path, work / path)
    (work / ".lake").mkdir()
    (work / ".lake/packages").symlink_to(PKGS, target_is_directory=True)
    version = run(["lean", "--version"], "toolchain.log", work)
    require("version 4.37.1," in version, version)
    checked = json.loads((work / "lake-manifest.json").read_text())["packages"]
    for pkg in checked:
        actual = subprocess.check_output(["git", "-C", PKGS / pkg["name"],
            "rev-parse", "HEAD"], text=True).strip()
        require(pkg["rev"] == actual, "Unexpected dependency " + pkg["name"])
        if pkg["name"] == "mathlib":
            require(actual == PIN, actual)
            require((PKGS / "mathlib/lean-toolchain").read_text().strip() ==
                (work / "lean-toolchain").read_text().strip(), "Toolchain mismatch")
    print(version.strip(), PIN, flush=True)
    print(run([sys.executable, "-IB", "lean_quality.py", "--files", *new],
        "source.log", work).strip(), flush=True)
    output = run(["lake", "build", "LogGas", "Thermal"], "build.log", work)
    require("warning:" not in output, "Review build warnings")
    print(output.splitlines()[-1], flush=True)
    for target in ["Thermal", "LogGas"]:
        result = run(["lake", "env", "leanchecker", "--verbose", target],
            "replay-" + target + ".log", work)
        expected = sorted("replaying " + str(p.with_suffix("")).replace("/", ".")
            for p in libraries[target])
        require(sorted(result.splitlines()) == expected, "Replay mismatch " + target)
        print(target, len(expected), "modules accepted by leanchecker", flush=True)
    for name in ["audit", "lint"]:
        text = run(["lake", "env", sys.executable, "-IB", name + ".py"], name + ".log", work)
        print(text.splitlines()[-1], flush=True)
    for target, sources in libraries.items():
        require(modules(target) == sources, "Source set changed during build " + target)
    for path in paths:
        require(sha(ROOT / path) == sha(work / path), "Changed during build " + str(path))
    (OUT / "SOURCES.sha256").write_text("".join(
        f"{sha(work / p)}  {p}\n" for p in sorted(paths)))
    print("Verification passed for the sources in SOURCES.sha256", flush=True)
