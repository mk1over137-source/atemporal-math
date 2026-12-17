"""Validate the immutable experiment inputs and retrieve public release assets."""

import gzip
import hashlib
import json
import os
import tempfile
import urllib.request
from pathlib import Path

from . import EXPERIMENT, REPOSITORY, ROOT

MANIFEST = json.loads((ROOT / "data/manifest.json").read_bytes())
FILES = MANIFEST["files"]
CACHE = ROOT / ".cache" / MANIFEST["release"]
TRAIN = "train.jsonl.gz"
LABELS = "labels.jsonl.gz"
TERMS = "rh-terms.jsonl.gz"
FREEZE = "63da9b11b9a782b1af33da45df5810c59519d3fcf2e25fa628fac15ecf5b92a3"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path, *, unpack=False):
    with (gzip.open if unpack else open)(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def verify_freeze():
    lock = EXPERIMENT / "FROZEN.sha256"
    require(digest(lock) == FREEZE, "Historical freeze changed")
    require(set(FILES) == {TRAIN, LABELS, TERMS}, "Unexpected release asset list")
    for line in lock.read_text().splitlines():
        expected, name = line.split()
        actual = FILES[TRAIN]["sha256"] if name == TRAIN else digest(EXPERIMENT / name)
        require(expected == actual, f"Frozen input changed: {name}")


def verify_asset(path, name, rebuilt=False):
    entry = FILES[name]
    if not path.is_file():
        raise ValueError(f"Missing {name}. Run python3 -m mathatlas fetch first.")
    if rebuilt:
        require(digest(path, unpack=True) == entry["raw_sha256"], f"Content mismatch: {name}")
    else:
        require(path.stat().st_size == entry["bytes"], f"Size mismatch: {name}")
        require(digest(path) == entry["sha256"], f"Digest mismatch: {name}")


def fetch(folder, name):
    """Publish only a fully verified file. Never overwrite a modified local copy."""
    require(name in FILES, "Unknown asset")
    folder.mkdir(exist_ok=True, parents=True)
    dest = folder / name
    if dest.exists():
        verify_asset(dest, name)
        return dest
    url = f"https://github.com/{REPOSITORY}/releases/download/{MANIFEST['release']}/{name}"
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        part = Path(temp) / name
        remaining = FILES[name]["bytes"]
        with urllib.request.urlopen(url, timeout=120) as response, part.open("xb") as out:
            require(response.geturl().startswith("https://"), "Expected HTTPS")
            while block := response.read(1024 * 1024):
                remaining -= len(block)
                require(remaining >= 0, f"Oversized download: {name}")
                out.write(block)
        verify_asset(part, name)
        os.link(part, dest)
    return dest
