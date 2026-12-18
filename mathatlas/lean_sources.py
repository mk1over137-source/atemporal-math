"""Static import graphs for the published Cogentic Lean projects.

Read sources as data. Imports are file dependencies, not proof-term references.
Target locations and placeholder markers are lexical evidence, not a kernel check.
"""

import hashlib
import json
import re
import tarfile
import tomllib
from collections import defaultdict
from graphlib import TopologicalSorter
from pathlib import Path, PurePosixPath

_METADATA = {"lake-manifest.json", "lakefile.toml", "lean-toolchain", "comparator.json"}
_MAX_FILE = 8 * 1024 * 1024
_MAX_TOTAL = 256 * 1024 * 1024
_NAME = re.compile(r"[\w']+(?:\.[\w']+)*")
_TOKEN = re.compile(r'/-|--[^\n]*|"(?:[^"\\]++|\\.)*+"|"', re.DOTALL)
_BLOCK = re.compile(r"/-|-/")


def _archive(source):
    """Stream one rooted, regular-file archive without extracting it to disk."""
    root = None
    seen = set()
    total = 0
    with tarfile.open(source, "r|gz") as tar:
        for member in tar:
            path = PurePosixPath(member.name)
            total += member.size
            if member.size < 0 or member.size > _MAX_FILE or total > _MAX_TOTAL:
                raise ValueError("Lean archive exceeds expected size")
            if (
                path.is_absolute()
                or ".." in path.parts
                or "\\" in member.name
                or not path.parts
                or path in seen
                or len(seen) >= 10_000
                or not (member.isfile() or member.isdir())
            ):
                raise ValueError(f"Invalid archive member: {member.name}")
            seen.add(path)
            root = root or path.parts[0]
            if path.parts[0] != root:
                raise ValueError("Expected one project root")
            if member.isdir():
                continue
            rel = path.relative_to(root).as_posix()
            if rel in _METADATA or rel.endswith(".lean"):
                yield rel, tar.extractfile(member).read()


def _directory(source):
    total = 0
    for path in source.rglob("*"):
        if path.is_symlink():
            raise ValueError(f"Unexpected symbolic link: {path}")
        rel = path.relative_to(source).as_posix()
        if rel not in _METADATA and not rel.endswith(".lean"):
            continue
        size = path.stat().st_size
        total += size
        if not path.is_file() or size > _MAX_FILE or total > _MAX_TOTAL:
            raise ValueError(f"Unexpected Lean source: {path}")
        yield rel, path.read_bytes()


def _clean(text):
    """Blank nested block comments, line comments and strings, preserving line numbers."""
    chunks = []
    pos = 0
    while match := _TOKEN.search(text, pos):
        chunks.append(text[pos : match.start()])
        pos = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                delim = _BLOCK.search(text, pos)
                if not delim:
                    raise ValueError("Unterminated Lean block comment")
                depth += 1 if delim[0] == "/-" else -1
                pos = delim.end()
        elif match[0] == '"':
            raise ValueError("Unterminated Lean string")
        chunks.append(" " + "\n" * text.count("\n", match.start(), pos))
    return "".join(chunks) + text[pos:]


def _scan(module, text, locations):
    # These releases use ordinary dotted names and single-line imports.
    imports, markers, names, audits = set(), [], [], []
    for number, line in enumerate(_clean(text).splitlines(), 1):
        words = line.split()
        if not words:
            continue
        if words[0] in {"import", "public", "meta"} and "import" in words:
            rest = words[words.index("import") + 1 :]
            if not rest or not all(_NAME.fullmatch(name) for name in rest):
                raise ValueError(f"Unsupported import: {module}:{number}")
            imports.update(rest)
        if words[0] == "namespace":
            if len(words) < 2:
                raise ValueError(f"Unsupported namespace: {module}:{number}")
            names.append(words[1])
        elif words[0] == "section" or words[:2] == ["noncomputable", "section"]:
            names.append("")
        elif words[0] == "end" and names:
            names.pop()
        elif words[0] in {"theorem", "lemma"} and len(words) > 1:
            name = ".".join(part for part in [*names, words[1].rstrip(":")] if part)
            locations[name].append((module, number))
        elif words[:2] == ["#print", "axioms"] and len(words) == 3:
            audits.append(words[2])
        if any(token in line for token in ("sorry", "axiom", "admit")):
            for token in re.findall(r"\b(?:sorryAx|sorry|axiom|admit)\b", line):
                markers.append({"line": number, "token": token})
    return sorted(imports), markers, audits


def _packages(metadata):
    if "lake-manifest.json" in metadata:
        source = "lake-manifest.json"
        rows = json.loads(metadata[source])["packages"]
    else:
        # The 5-torsion archive pins Mathlib directly and has no transitive lockfile.
        source = "lakefile.toml"
        rows = tomllib.loads(metadata[source])["require"]
    packages = []
    for row in rows:
        url = row.get("url") or row.get("git", "")
        if (
            not re.fullmatch(r"https://github\.com/[\w-]+/[\w-][\w.-]*", url)
            or not re.fullmatch(r"[0-9a-f]{40}", row.get("rev", ""))
            or not re.fullmatch(r"[\w-]+", row.get("name", ""))
        ):
            raise ValueError("Expected a pinned GitHub dependency")
        packages.append({"name": row["name"], "url": url, "rev": row["rev"]})
    if not packages or len({p["name"] for p in packages}) != len(packages):
        raise ValueError("Missing or duplicate Lean package pins")
    return source, sorted(packages, key=lambda p: p["name"])


def _targets(metadata, audits, internal, locations):
    roots = []
    challenge = None
    if "comparator.json" in metadata:
        config = json.loads(metadata["comparator.json"])
        challenge = config["challenge_module"]
        for role in ("challenge", "solution"):
            roots.append((role, config[role + "_module"], config["theorem_names"]))
    elif audits:
        roots.append(("audit", "check_axioms", audits))
    else:
        raise ValueError("Missing comparator or check_axioms targets")

    def closure(root):
        seen, pending = set(), [root]
        while pending:
            node = pending.pop()
            if node not in seen:
                seen.add(node)
                pending.extend(internal[node])
        return seen

    targets = []
    for role, root, names in roots:
        if root not in internal or not names:
            raise ValueError(f"Missing target module or names: {root}")
        available = closure(root)
        if role == "solution" and challenge in available:
            raise ValueError("Solution graph imports its challenge module")
        for name in names:
            hits = [(mod, line) for mod, line in locations[name] if mod in available]
            if len(hits) != 1:
                raise ValueError(f"Expected a unique declaration of {name} from {root}")
            module, line = hits[0]
            targets.append(
                dict(
                    name=name,
                    role=role,
                    entry=root,
                    module=module,
                    line=line,
                    reachable_modules=len(closure(module)),
                )
            )
    return targets


def build_graph(source: Path) -> dict:
    """Index one pinned Lean source directory or one project tar.gz, without running Lean."""
    if source.is_symlink():
        raise ValueError("Expected a project directory or tarball, not a symbolic link")
    files = _directory(source) if source.is_dir() else _archive(source)
    metadata, modules, locations, audits = {}, {}, defaultdict(list), []
    for path, data in files:
        text = data.decode("utf-8")
        if path in _METADATA:
            metadata[path] = text
            continue
        module = path[:-5].replace("/", ".")
        if not _NAME.fullmatch(module) or module in modules:
            raise ValueError(f"Invalid or duplicate module: {path}")
        imports, markers, names = _scan(module, text, locations)
        if module == "check_axioms":
            audits = names
        row = dict(path=path, sha256=hashlib.sha256(data).hexdigest(), imports=imports)
        if markers:
            row["markers"] = markers
        modules[module] = row
    toolchain = metadata.get("lean-toolchain", "").strip()
    if not re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+", toolchain):
        raise ValueError("Missing or invalid Lean toolchain")
    internal = {}
    external = set()
    for mod, row in modules.items():
        internal[mod] = [dep for dep in row["imports"] if dep in modules]
        external.update(dep for dep in row["imports"] if dep not in modules)
    for dep in external:
        if dep.split(".")[0] not in {"Mathlib", "Lean", "Init", "Std"}:
            raise ValueError(f"Unresolved import {dep}")
    TopologicalSorter(internal).prepare()  # Reject cycles.
    try:
        package_source, packages = _packages(metadata)
        targets = _targets(metadata, audits, internal, locations)
    except (KeyError, TypeError, AttributeError) as exc:
        raise ValueError(f"Malformed Lean package or target metadata: {exc}") from exc
    edges = sum(map(len, internal.values()))
    return dict(
        lean_toolchain=toolchain,
        package_source=package_source,
        packages=packages,
        modules=dict(sorted(modules.items())),
        targets=targets,
        counts=dict(
            modules=len(modules),
            internal_imports=edges,
            external_imports=sum(len(r["imports"]) for r in modules.values()) - edges,
            external_modules=len(external),
        ),
    )
