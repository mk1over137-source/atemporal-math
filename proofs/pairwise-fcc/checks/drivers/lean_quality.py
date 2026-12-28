"""FCC source screening, memory guard and dependency discovery."""
from __future__ import annotations
import os, re, subprocess, threading, tomllib
from pathlib import Path

# A fast source screen, not an alternative to Lean elaboration or kernel replay.
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|partial|set_option|"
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
RAW = re.compile(r"""(?<![\w.!?'»])r(#*)\"""")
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
        elif raw := RAW.match(text, i):
            i = text.find('"' + raw[1], raw.end())
            if i == -1:
                raise ValueError("unclosed string")
            i += 1 + len(raw[1])
        elif text.startswith("'\\\"'", i):
            i += 4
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


def memory_pressure() -> int:
    """The macOS level: 1 normal, 2 warning, 4 critical. Other systems report 1."""
    try:
        return int(subprocess.check_output(
            ["sysctl", "-n", "kern.memorystatus_vm_pressure_level"], stderr=subprocess.DEVNULL))
    except (OSError, subprocess.CalledProcessError):
        return 1


class MemoryGate:
    """Hold back new Lean processes while memory is short. One may always run, so work continues."""

    def __init__(self, pressure=memory_pressure, pause: float = 5):
        self.pressure, self.pause = pressure, pause
        self.turn = threading.Condition()
        self.running = 0

    def __enter__(self):
        with self.turn:
            while self.running and self.pressure() > 1:
                self.turn.wait(self.pause)
            self.running += 1

    def __exit__(self, *_):
        with self.turn:
            self.running -= 1
            self.turn.notify_all()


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
    if subprocess.check_output(["git", "-C", str(checkout), "status", "--porcelain",
                                "--untracked-files=no"], text=True).strip():
        raise ValueError(f"Uncommitted changes in {checkout}")
    # The other packages sit beside Mathlib, or inside it when Lake runs from the Mathlib folder.
    homes = {checkout.parent, checkout / ".lake/packages"}
    libraries = []
    for p in paths:
        if (len(p.parents) < 5 or p.parts[-4:] != (".lake", "build", "lib", "lean")
                or p.parents[3] == local.resolve()):
            continue
        if p.parents[4] not in homes:
            print(f"Ignored {p} on LEAN_PATH: not beside or inside {checkout}", file=sys.stderr)
            continue
        if p != providers[0] and (p / "Mathlib").is_dir():
            raise ValueError(f"Second Mathlib on LEAN_PATH: {p}")
        libraries.append(str(p))
    return rev, libraries
