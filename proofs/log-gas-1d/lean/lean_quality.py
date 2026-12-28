"""Offline Lean source checks. Standard library only."""
from __future__ import annotations

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tomllib

# Standalone tools and archived stubs that the whole-repository mode exempts. This archive has none,
# and its verifier passes the files to check by name.
DRIVERS: set[str] = set()
STUB = ""
STUB_HASH = ""

# A fast source screen, not an alternative to Lean elaboration or kernel replay.
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|partial|set_option|"
    r"run_cmd|run_tac|initialize|builtin_initialize|elab|elab_rules|meta|macro_rules)\b"
    r"|\bnolint\b|\+\s*native\b|\bnative\s*:=\s*true\b"
    r"|^(?:[ \t]*(?:private|public|protected)\s+)*[ \t]*axioms\b"
    r"|#(?:eval|guard_msgs|exit)\b|^(?:[ \t]*(?:public|private|scoped)\s+)*[ \t]*macro\b"
    r"|\bimport\s+(?:all\s+)?(?:Lean|Lake|Mathlib\.Lean)\b", re.M
)
DECL = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example|structure|class|inductive)\s+(\S+)", re.M
)
END = re.compile(r"^(?:end|namespace|section|variable|include|omit|open|notation)\b", re.M)


def code(text: str) -> str:
    """Mask nested comments and literal strings without changing source coordinates."""
    result = list(text)
    i = 0
    while i < len(text):
        start = i
        if text.startswith("--", i):
            i = text.find("\n", i)
            if i == -1:
                i = len(text)
        elif text.startswith("/-", i):
            depth = 1
            i += 2
            while depth and i < len(text):
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            if depth:
                raise ValueError("unclosed block comment")
        elif text[i] == '"' and text[i-1:i+2] != "'\"'":
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            if i >= len(text):
                raise ValueError("unclosed string")
            i += 1
        else:
            i += 1
            continue
        result[start:i] = ["\n" if c == "\n" else " " for c in text[start:i]]
    return "".join(result)


def source_checks(name: str, text: str) -> tuple[list[str], list[str]]:
    try:
        clean = code(text)
    except ValueError as error:
        return [f"{name}: {error}"], []
    errors = []
    for hit in BANNED.finditer(clean):
        line = clean.count("\n", 0, hit.start()) + 1
        errors.append(f"{name}:{line}: prohibited in proof source: {hit[0].strip()}")
    # Q5 uses estimated spans for triage only. Inspect the proof itself before splitting.
    findings = []
    decls = list(DECL.finditer(clean))
    for j, decl in enumerate(decls):
        stop = decls[j+1].start() if j+1 < len(decls) else len(clean)
        end = END.search(clean, decl.start(), stop)
        body = clean[decl.start():end.start() if end else stop].rstrip()
        size = body.count("\n") + 1
        if size > 50:
            line = clean.count("\n", 0, decl.start()) + 1
            findings.append(f"{name}:{line}: Q5 inspect {decl[1]} ({size} lines including signature)")
    return errors, findings


def pinned_paths(local: Path, version: str) -> tuple[str, list[str]]:
    """Resolve the actual Mathlib library from Lake, excluding unrelated project outputs."""
    config = tomllib.loads((local / "lakefile.toml").read_text())
    rev, = [r["rev"] for r in config["require"] if r["name"] == "mathlib"]
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise ValueError("Expected an exact Mathlib Git revision")
    release = (local / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {release}," not in version:
        raise ValueError(f"Expected Lean {release}, got {version}")
    paths = [Path(s).resolve() for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s]
    providers = [p for p in dict.fromkeys(paths) if (p / "Mathlib.olean").is_file()]
    if len(providers) != 1 or providers[0].parts[-4:] != (".lake", "build", "lib", "lean"):
        raise ValueError("Use lake env with one prebuilt Mathlib checkout on LEAN_PATH")
    checkout = providers[0].parents[3]
    actual = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"],
                                     text=True).strip()
    if actual != rev:
        raise ValueError(f"Mathlib revision mismatch, expected {rev}, found {actual}")
    libraries = [str(p) for p in paths if len(p.parents) >= 5 and p.parts[-4:] == (".lake", "build", "lib", "lean")
                 and p.parents[4] == checkout.parent]
    return rev, libraries


def paths_for_review(root: Path, base: str | None, paper: str | None,
                     staged: bool = False) -> list[Path]:
    """Select either the index changes alone or the working tree including new modules."""
    def git(*args: str) -> list[str]:
        raw = subprocess.check_output(["git", *args], cwd=root)
        return [s for s in raw.decode().split("\0") if s]

    if paper and not re.fullmatch(r"[a-z0-9][a-z0-9-]*", paper):
        raise ValueError("Expected one manuscript directory name")
    folder = "manuscripts/" + (paper + "/" if paper else "")
    if not (root / folder).is_dir():
        raise ValueError(f"Unknown manuscript directory {folder}")
    if staged:
        files = git("diff", "--cached", "--no-renames", "--name-only", "--diff-filter=ACMT",
                    "-z", "--", folder)
    elif base is None:
        files = git("ls-files", "-z", "--", folder)
    else:
        revision, = git("rev-parse", "--verify", "--end-of-options", base+"^{commit}")
        files = git("diff", "--no-renames", "--name-only", "--diff-filter=ACMT",
                    "-z", revision.strip(), "--", folder)
    if not staged:
        files += git("ls-files", "-z", "--others", "--exclude-standard", "--", folder)
    return sorted(root / f for f in set(files) if f.endswith(".lean"))


def read_source(root: Path, path: Path, staged: bool) -> bytes:
    if staged:
        relative = path.relative_to(root).as_posix()
        record = subprocess.check_output(
            ["git", "--literal-pathspecs", "ls-files", "--stage", "-z", "--", relative], cwd=root)
        if not record.startswith((b"100644 ", b"100755 ")) or record.count(b"\0") != 1:
            raise ValueError("expected one regular staged file")
        blob = record.split(b" ", 2)[1].decode("ascii")
        return subprocess.check_output(["git", "cat-file", "blob", blob], cwd=root)
    if path.is_symlink() or path.resolve() != path or not path.is_file():
        raise ValueError("expected a regular file")
    return path.read_bytes()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--base", default="HEAD", help="compare working tree to this Git revision")
    selection.add_argument("--all", action="store_true", help="include unchanged historical sources")
    selection.add_argument("--staged", action="store_true", help="check only changes in the Git index")
    selection.add_argument("--files", nargs="+", type=Path, metavar="FILE",
                           help="screen specific proof files without Git or driver exceptions")
    parser.add_argument("--paper", help="limit to a manuscript directory name")
    opts = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    if opts.files:
        if opts.paper or any(p.suffix != ".lean" for p in opts.files):
            parser.error("--files expects Lean source paths and cannot be combined with --paper")
        files = [p.parent.resolve() / p.name for p in opts.files]
    else:
        files = paths_for_review(root, None if opts.all else opts.base, opts.paper, opts.staged)
    errors, findings, tools = [], [], []
    for path in files:
        name = str(path) if opts.files else path.relative_to(root / "manuscripts").as_posix()
        try:
            raw = read_source(root, path, opts.staged)
            source = raw.decode("utf-8")
        except ValueError as error:
            errors.append(f"{name}: {error}")
            continue
        if not opts.files and (name in DRIVERS or
                               (name == STUB and hashlib.sha256(raw).hexdigest() == STUB_HASH)):
            tools.append(name)
        else:
            risk, review = source_checks(name, source)
            errors.extend(risk)
            findings.extend(review)
    for row in tools:
        print("Separate driver or original statement:", row)
    for row in findings + errors:
        print(row)
    print(f"{len(files)-len(tools)} Lean sources, {len(tools)} separate inputs, "
          f"{len(findings)} Q5 review candidates, {len(errors)} source violations.")
    return int(bool(errors))


if __name__ == "__main__":
    raise SystemExit(main())
