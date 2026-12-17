"""Convert the native Lean readers' outputs into the public JSONL streams."""

import json
from argparse import ArgumentParser
from collections import Counter
from gzip import GzipFile
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}


def encode(record):
    return (json.dumps(record, ensure_ascii=False, separators=(",", ":")) + "\n").encode()


def rows(path):
    with path.open(encoding="utf-8") as stream:
        yield from map(json.loads, stream)


def export_mathlib(work, output):
    raw = work / "mathlib.jsonl"
    ids, theorems = {}, {}
    for name, mod, kind, _, _, _, axioms in rows(raw):
        if not mod.startswith("Mathlib.") or name == "RiemannHypothesis":
            raise ValueError(f"Disallowed declaration {mod}/{name}")
        if set(axioms) - ALLOWED_AXIOMS:
            continue
        if name in ids:
            raise ValueError(f"Repeated name: {name}")
        ids[name] = sha256(("lean4:" + name).encode()).hexdigest()[:16]
        if kind == "theorem":
            theorems[name] = ids[name]

    if len(ids) != len(set(ids.values())):
        raise ValueError("ID collision")
    if (len(ids), len(theorems)) != (313107, 251931):
        raise ValueError(f"Wrong source or toolchain? {len(ids)} names, {len(theorems)} theorems")

    packed = []
    for name, mod, kind, line, types, values, _ in rows(raw):
        if name not in ids:
            continue
        symbols = sorted({ids[d] for d in types if d != name and d in ids})
        uses = sorted({theorems[d] for d in values if d != name and d in theorems})
        path = mod.replace("«", "").replace("»", "").replace(".", "/") + ".lean"
        graph = dict(id=ids[name], kind=kind, symbols=symbols, uses=uses)
        label = dict(id=ids[name], name=name, path=path, line=line)
        packed.append((ids[name], encode(graph), encode(label)))

    packed.sort()
    with (
        GzipFile(output / "train.jsonl.gz", "wb", compresslevel=3, mtime=0) as train,
        GzipFile(output / "labels.jsonl.gz", "wb", compresslevel=6, mtime=0) as labels,
    ):
        for _, graph, label in packed:
            train.write(graph)
            labels.write(label)

    names = json.loads((work / "query.json").read_text(encoding="utf-8"))
    target = {"query": sorted(ids[k] for k in names if k in ids), "focus": ids["riemannZeta"]}
    if len(target["query"]) != 15:
        raise ValueError("Unexpected number of query symbols")
    (output / "target.json").write_bytes((json.dumps(target) + "\n").encode())


def export_rh(work, output):
    locations = {}
    for path in (work / "files.txt").read_text(encoding="utf-8").splitlines():
        data = json.loads((work / "lib" / (path + ".ilean")).read_bytes())
        if data["module"] != path.replace("/", "."):
            raise ValueError(f"Wrong module for {path}")
        locations[path] = data["decls"]
    counts = Counter()
    # Preserve the original stream name in the gzip header.
    with GzipFile(output / "terms.jsonl.gz", "wb", compresslevel=3, mtime=0) as dest:
        for path, name, kind, types, values in rows(work / "rh.jsonl"):
            pos = locations[path].get(name)
            row = dict(
                module=path.replace("/", "."),
                name=name,
                kind=kind,
                line=pos[4] + 1 if pos else None,
                span=[pos[0] + 1, pos[1], pos[2] + 1, pos[3]] if pos else None,
                type_refs=types,
                value_refs=values,
            )
            dest.write(encode(row))
            counts[name] += 1
    if (len(locations), counts.total(), len(counts)) != (819, 61518, 61094):
        raise ValueError("Unexpected module, occurrence or declaration counts")
    (output / "terms.jsonl.gz").rename(output / "rh-terms.jsonl.gz")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", choices=["mathlib", "rh"])
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=args.output) as tmp:
        stage = Path(tmp)
        if args.source == "mathlib":
            export_mathlib(args.work, stage)
        else:
            export_rh(args.work, stage)
        for path in stage.iterdir():
            dest = args.output / path.name
            path.replace(dest)
            print(dest)


if __name__ == "__main__":
    main()
