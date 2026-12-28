"""Optional local compilation checkpoints. No cache is consulted by default."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def encode(obj) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":")).encode()


def file_hash(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def tree_hash(folder: Path) -> str:
    """Hash relative names and file contents, including real toolchain and library bytes."""
    def fail(error):
        raise error

    digest = hashlib.sha256()
    for base, dirs, names in os.walk(folder, onerror=fail):
        dirs.sort()
        if any((Path(base) / d).is_symlink() for d in dirs):
            raise ValueError(f"Resume requires real directories in {folder}")
        for name in sorted(names):
            path = Path(base) / name
            digest.update(encode([str(path.relative_to(folder)), file_hash(path)]))
    return digest.hexdigest()


def artifact_hashes(stem: Path) -> dict[str, str]:
    # Lean module files can have .olean.server, .olean.private, .ir, and
    # .ir.sig sidecars. Capture the whole family, including the linted input.
    paths = list(stem.parent.glob(stem.name + ".*"))
    if any(p.is_symlink() or not p.is_file() for p in paths):
        raise ValueError(f"Unexpected artifact under {stem}")
    outputs = {p.name[len(stem.name):]: file_hash(p) for p in paths}
    if ".olean" not in outputs or ".lean" not in outputs:
        raise ValueError(f"Incomplete compiler artifacts for {stem}")
    return outputs


class Checkpoints:
    """Each completed entry is published by a directory rename after lint success."""

    def __init__(self, folder: Path, context: dict):
        self.folder = folder
        folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        config = folder / "context.json"
        if config.is_file():
            if config.read_bytes() != encode(context):
                raise ValueError(f"Resume inputs changed. Use a new checkpoint directory instead of {folder}")
        elif any(folder.iterdir()):
            raise ValueError(f"Expected an empty or existing checkpoint directory at {folder}")
        else:
            with config.open("xb") as handle:
                handle.write(encode(context))
        self.context = sha(encode(context))

    def compile(self, name, source, dependencies, run, check):
        stem = source.with_suffix("")
        entry = self.folder / name
        header = dict(context=self.context, module=name, input=file_hash(source), imports=dependencies)
        if entry.exists():
            if entry.is_symlink() or not entry.is_dir():
                raise ValueError(f"Invalid checkpoint directory for {name}")
            record = (entry / "record.json").read_bytes()
            report = (entry / "output.txt").read_text(encoding="utf-8")
            outputs = artifact_hashes(entry / "build")
            if outputs[".lean"] != header["input"] or record != encode(
                    dict(**header, artifacts=outputs, report=sha(report.encode()))):
                raise ValueError(f"Changed checkpoint or dependency for {name}")
            check(report)
            for ext in outputs:
                if ext != ".lean":
                    shutil.copyfile(entry / ("build" + ext), stem.with_name(stem.name + ext))
            if artifact_hashes(stem) != outputs:
                raise ValueError(f"Restored bytes differ for {name}")
            return sha(record), True

        report = run()
        check(report)
        outputs = artifact_hashes(stem)
        if outputs[".lean"] != header["input"]:
            raise ValueError(f"Changed compiler input for {name}")
        record = encode(dict(**header, artifacts=outputs, report=sha(report.encode())))
        temp = Path(tempfile.mkdtemp(prefix=".partial-", dir=self.folder))
        try:
            for ext in outputs:
                shutil.copyfile(stem.with_name(stem.name + ext), temp / ("build" + ext))
            if artifact_hashes(temp / "build") != outputs:
                raise ValueError(f"Checkpoint copy differs for {name}")
            (temp / "output.txt").write_bytes(report.encode())
            (temp / "record.json").write_bytes(record)
            os.rename(temp, entry)
        finally:
            if temp.exists():
                shutil.rmtree(temp)
        return sha(record), False
