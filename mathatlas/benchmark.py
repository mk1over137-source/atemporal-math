"""Run the historical ranking algorithm, then independently traverse proof terms."""

import gzip
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from collections import defaultdict, deque
from pathlib import Path

from . import EXPERIMENT, ROOTS
from .assets import (
    FILES,
    FREEZE,
    LABELS,
    TERMS,
    TRAIN,
    digest,
    require,
    verify_asset,
    verify_freeze,
)


def load(name):
    return json.loads((EXPERIMENT / name).read_bytes())


def id_for(name):
    return hashlib.sha256(("lean4:" + name).encode()).hexdigest()[:16]


def score(ids, hits):
    return {"top10": sum(i in hits for i in ids[:10]), "top50": sum(i in hits for i in ids[:50])}


def saved_rows():
    with (EXPERIMENT / "rankings.jsonl").open(encoding="utf-8") as f:
        return list(map(json.loads, f))


def verify_report():
    """Cheap offline consistency check. No external files or network access."""
    verify_freeze()
    report = load("results.json")
    require(report["protocol_sha256"] == FREEZE, "Protocol digest")
    require(report["terms_sha256"] == FILES[TERMS]["sha256"], "Proof terms digest")
    require(
        report["predictions_sha256"] == digest(EXPERIMENT / "predictions.json"),
        "Predictions digest",
    )
    frozen = load("predictions.json")
    require(report["training"] == frozen["training"], "Training theorem count")
    models = frozen["predictions"]
    rows = saved_rows()
    by_rank = {(r["method"], r["rank"]): r for r in rows}
    require(len(rows) == len(by_rank) == 350, "Expected 350 unique ranking rows")
    for method, ids in models.items():
        require(len(set(ids)) == len(ids) == 50, f"Invalid ranking: {method}")
        hits = {key: set() for key in ROOTS}
        archive_count = 0
        for rank, uid in enumerate(ids, 1):
            row = by_rank[method, rank]
            require(uid == row["id"] == id_for(row["name"]), "Ranking ID mismatch")
            require(isinstance(row["in_archive"], bool), "Invalid archive flag")
            archive_count += row["in_archive"]
            for key, root in ROOTS.items():
                proof = row[key]
                if proof is not None:
                    require(row["in_archive"], "Witness outside archive")
                    path = proof["chain"]
                    require(path[0] == root and path[-1] == row["name"], "Invalid witness")
                    hits[key].add(uid)
        for key in ROOTS:
            expected = report["results"][key]["controls"][method]
            require(expected["n"] == len(ids), f"Ranking length: {method}")
            require(expected["archive_top50"] == archive_count, f"Archive top 50: {key}/{method}")
            for metric, n in score(ids, hits[key]).items():
                require(n == expected[metric], f"Wrong {metric} for {method}")
    return report


def predict(folder, rebuilt=False):
    verify_freeze()
    verify_asset(folder / TRAIN, TRAIN, rebuilt)
    with tempfile.TemporaryDirectory() as temp:
        box = Path(temp)
        for p in (folder / TRAIN, EXPERIMENT / "target.json", EXPERIMENT / "predict.py"):
            shutil.copyfile(p, box / p.name)
        subprocess.run([sys.executable, "-I", "predict.py"], cwd=box, check=True)
        actual = (box / "predictions.json").read_bytes().replace(b"\r\n", b"\n")
    require(actual == (EXPERIMENT / "predictions.json").read_bytes(), "Frozen ranking changed")
    return json.loads(actual)["predictions"]


def read_labels(folder):
    """Check the mask against the public labels before revealing the candidates."""
    names = {}
    theorems = {}
    with gzip.open(folder / TRAIN) as train, gzip.open(folder / LABELS) as labels:
        for features, reveal in zip(map(json.loads, train), map(json.loads, labels), strict=True):
            name, uid = reveal["name"], reveal["id"]
            require(
                reveal["path"].startswith("Mathlib/") and name != "RiemannHypothesis",
                "Invalid label",
            )
            require(uid == features["id"] == id_for(name) and uid not in names, "Misaligned labels")
            require(
                set(features) == {"id", "kind", "uses", "symbols"}, "Unexpected training fields"
            )
            names[uid] = name
            if features["kind"] == "theorem":
                theorems[uid] = name
    require(len(names) == FILES[TRAIN]["rows"], "Training size")
    require(len(theorems) == load("predictions.json")["training"], "Training theorem count")
    query = set(load("query.json"))
    masked = load("target.json")
    require(masked["query"] == sorted(k for k, v in names.items() if v in query), "Query mask")
    require(names[masked["focus"]] == "riemannZeta", "Zeta control")
    return theorems


def read_terms(path, wanted):
    """Keep all occurrences of repeated names. Intern strings to limit peak memory."""
    graph = defaultdict(list)
    locations = defaultdict(set)
    with gzip.open(path) as f:
        for r in map(json.loads, f):
            pair = tuple(tuple(map(sys.intern, r[k])) for k in ("type_refs", "value_refs"))
            graph[r["name"]].append(pair)
            for callee in wanted.intersection(pair[1]):
                locations[callee].add((r["name"], r["module"], r["line"]))
    return graph, locations


def traverse(graph, root, eligible, *, value_only=False):
    """Follow internal edges. Count only final value references to external theorems."""
    distance = {root: 0}
    queue = deque([root])
    hits = set()
    while queue:
        node = queue.popleft()
        for types, values in graph[node]:
            for deps in (values,) if value_only else (values, types):
                for ref in deps:
                    if ref in graph and ref not in distance:
                        distance[ref] = distance[node] + 1
                        queue.append(ref)
            hits.update(r for r in values if r in eligible and r not in graph)
    return distance, hits


def check_archive(graph, known, rows, report):
    """Check the archive diagnostic, including declarations unreachable from either root."""
    archive = {
        ref
        for declarations in graph.values()
        for _, values in declarations
        for ref in values
        if ref in known and ref not in graph
    }
    for key in ROOTS:
        require(len(archive) == report["results"][key]["archive_all"], f"Archive count: {key}")
    for row in rows:
        name = row["name"]
        require(row["in_archive"] is (name in archive), f"Archive membership: {name}")


def check_witness(row, key, graph, locations, distance, hits):
    name, witness = row["name"], row[key]
    require((name in hits) == (witness is not None), f"Hit mismatch: {name}")
    if witness is None:
        return
    path = witness["chain"]
    callsites = locations[name]
    callers = {n for n, _, _ in callsites if n in distance}
    require(len(callers) == witness["direct_callers"], f"Caller count: {name}")
    require(len(path) == min(distance[c] for c in callers) + 2, f"Path length: {name}")
    site = (path[-2], witness["caller_module"], witness["caller_line"])
    require(site in callsites, f"Caller location: {name}")
    for parent, child in zip(path, path[1:-1]):
        require(any(child in t or child in v for t, v in graph[parent]), f"Missing link: {child}")


def reproduce(folder, rebuilt=False):
    models = predict(folder, rebuilt)
    print("Frozen predictions reproduced byte for byte.", flush=True)
    report = verify_report()
    for asset in (LABELS, TERMS):
        verify_asset(folder / asset, asset, rebuilt)
    labels = read_labels(folder)
    wanted = {labels[i] for ranking in models.values() for i in ranking}
    graph, locations = read_terms(folder / TERMS, wanted)
    require(len(graph) == 61094, "Proof graph size")
    known = set(labels.values())
    rows = saved_rows()
    check_archive(graph, known, rows, report)
    for key, root in ROOTS.items():
        distance, hits = traverse(graph, root, known)
        _, strict = traverse(graph, root, known, value_only=True)
        expected = report["results"][key]
        require(len(hits) == expected["reachable_old_theorems"], f"Target count: {key}")
        for method, ids in models.items():
            names = [labels[i] for i in ids]
            for metric, n in score(names, hits).items():
                require(n == expected["controls"][method][metric], f"Recomputed {metric}: {method}")
            require(score(names, strict) == score(names, hits), f"Sensitivity check: {method}")
        for row in rows:
            check_witness(row, key, graph, locations, distance, hits)
        print(
            f"{key}: {len(distance):,} reachable names, {len(hits):,} matches, {len(strict):,} value-only."
        )
    return report
