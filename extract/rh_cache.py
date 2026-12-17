"""Stage the pinned upstream RH build. Fetch and unpack are separate commands."""

import argparse
import gzip
import hashlib
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

BASE = "https://rh-cache.taucetiproject.org/"
MANIFEST = "1d60fefb8a8ce4cf142ad21fcb98f4ee1b25b2bc9867008e4d374d2f44c12757"
FINGERPRINT = "070a5a04c6bd95c74cb38c64a9a849f28daa8989330f5146b623e45894a6626d"


def checked(path, digest):
    return path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == digest


def fetch_file(path, digest, url):
    if checked(path, digest):
        return
    if path.exists():
        raise ValueError(f"Refusing to replace a mismatched file: {path}")
    tmp = path.with_suffix(".partial")
    # Do not follow redirects or download unbounded responses.
    subprocess.run(
        [
            "curl",
            "--disable",
            "--proto",
            "=https",
            "--fail",
            "--silent",
            "--show-error",
            "--max-time",
            "90",
            "--max-filesize",
            "2097152",
            "--retry",
            "2",
            "--output",
            tmp,
            BASE + url,
        ],
        check=True,
    )
    if not checked(tmp, digest):
        raise ValueError(f"Digest mismatch: {tmp}")
    tmp.replace(path)


def manifest(cache):
    path = cache / "ci-modules.jsonl.gz"
    if not checked(path, MANIFEST):
        raise ValueError("Missing or incorrect CI manifest")
    with gzip.open(path) as f:
        header = json.loads(next(f))
        rows = list(map(json.loads, f))
    if header["input_fingerprint"] != FINGERPRINT or len(rows) != 819:
        raise ValueError("Unexpected CI build")
    return rows


def fetch(cache):
    cache.mkdir(parents=True, exist_ok=True)
    fetch_file(
        cache / "ci-modules.jsonl.gz",
        MANIFEST,
        f"grh-lean/grh/module-manifests/{MANIFEST}.jsonl.gz",
    )

    def module_file(row):
        _, _, file, digest = row
        fetch_file(
            cache / file,
            digest,
            "artifacts/leanprover-community/riemann-hypothesis-grh-lean/grh/"
            + file.removesuffix(".ltar")
            + ".art",
        )

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(module_file, manifest(cache)))
    print("Verified 819 CI artifacts. No objects were unpacked.")


def unpack(cache, work):
    version = subprocess.check_output(["lean", "--version"], text=True)
    if not version.startswith("Lean (version 4.37.0,"):
        raise ValueError("Expected Lean 4.37.0 on PATH")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    files = []
    jobs = []
    for mod, key, file, digest in manifest(cache):
        if not checked(cache / file, digest):
            raise ValueError(f"Missing or incorrect artifact: {file}")
        part = Path(*mod.split("."))
        files.append(part.as_posix())
        bases = [work / kind / part.parent for kind in ("lib", "ir")]
        jobs.append(dict(file=str(cache / file), hash=key, base=list(map(str, bases))))
    work.mkdir(parents=True, exist_ok=False)
    for job in jobs:
        for directory in job["base"]:
            Path(directory).mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [prefix / "bin" / "leantar", "-x", "-j", "--jobs", "4", "-"],
        input=json.dumps(jobs).encode(),
        cwd=work,
        check=True,
    )
    for name in files:
        for ext in (".ilean", ".olean", ".olean.private", ".olean.server"):
            if not (work / "lib" / (name + ext)).is_file():
                raise ValueError(f"Missing object: {name}{ext}")
    (work / "files.txt").write_text("".join(x + "\n" for x in files), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("fetch").add_argument("cache", type=Path)
    prepare = sub.add_parser("unpack")
    prepare.add_argument("cache", type=Path)
    prepare.add_argument("work", type=Path)
    args = parser.parse_args()
    if args.command == "fetch":
        fetch(args.cache.resolve())
    else:
        unpack(args.cache.resolve(), args.work.resolve())


if __name__ == "__main__":
    main()
