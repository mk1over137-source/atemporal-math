"""Explore the Atemporal Math atlas and reproduce the Riemann benchmark."""

import argparse
import gzip
import json
import subprocess
import sys
from pathlib import Path

from . import ROOT, ROOTS
from .assets import CACHE, FILES, LABELS, TERMS, TRAIN, fetch, require, verify_asset, verify_freeze
from .benchmark import (
    load,
    predict,
    read_labels,
    read_terms,
    reproduce,
    saved_rows,
    score,
    traverse,
    verify_report,
)


def table(report, key):
    print(f"{key.upper()} · known references among the first 10 and 50 candidates")
    print(f"{'Method':<20} {'@10':>4} {'@50':>5}")
    for method, result in report["results"][key]["controls"].items():
        print(f"{method:<20} {result['top10']:>4} {result['top50']:>5}")


def trace(method, rank, key):
    verify_report()
    for row in saved_rows():
        if row["method"] == method and row["rank"] == rank:
            hit = row[key]
            if not hit:
                print(f"{row['name']}: no direct value match at the package boundary.")
                return
            print(" → ".join(hit["chain"]))
            print(f"{hit['direct_callers']:,} distinct callers")
            print(hit["caller_module"], "line", hit["caller_line"] or "unknown")
            return
    raise ValueError("No such prediction. Choose a rank from 1 through 50.")


def lookup(folder, name):
    for f in (LABELS, TRAIN):
        verify_asset(folder / f, f)
    with gzip.open(folder / LABELS) as f:
        labels = {r["id"]: r for r in map(json.loads, f)}
    with gzip.open(folder / TRAIN) as f:
        for row in map(json.loads, f):
            label = labels[row["id"]]
            if name in (label["name"], row["id"]):
                print(
                    json.dumps(
                        {
                            **label,
                            "kind": row["kind"],
                            "symbols": [labels[x]["name"] for x in row["symbols"]],
                            "uses": [labels[x]["name"] for x in row["uses"]],
                        },
                        ensure_ascii=False,
                        indent=2,
                    )
                )
                return
    raise ValueError("No exact Lean name or ID in the earlier library")


def evaluate(folder, ranks, key):
    verify_freeze()
    for asset in FILES:
        verify_asset(folder / asset, asset)
    require(
        isinstance(ranks, list)
        and len(ranks) == 50
        and all(isinstance(x, str) for x in ranks)
        and len(set(ranks)) == 50,
        "Use a JSON array of 50 distinct earlier theorem IDs",
    )
    labels = read_labels(folder)
    require(all(uid in labels for uid in ranks), "Unknown ID or non-theorem")
    graph, _ = read_terms(folder / TERMS, set())
    _, hits = traverse(graph, ROOTS[key], set(labels.values()))
    print(json.dumps(score([labels[i] for i in ranks], hits)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    for verb, description in {
        "verify": "Check all saved rankings and the historical freeze offline",
        "trace": "Follow a stored path to a prediction",
        "sample": "Explore the small bundled example without a download",
        "fetch": "Download and verify pinned data from GitHub Releases",
        "predict": "Recompute the original predictions without labels or proof terms",
        "reproduce": "Recompute predictions, both proof graphs, scores and witnesses",
        "score": "Evaluate an alternative ranking of 50 opaque IDs",
        "lookup": "Look up a Mathlib theorem and its direct dependencies",
    }.items():
        p = commands.add_parser(verb, help=description)
        if verb in {"fetch", "predict", "reproduce", "score", "lookup"}:
            p.add_argument(
                "--data", type=Path, default=CACHE, help="Directory for the three release assets"
            )
        if verb in {"verify", "trace", "score"}:
            p.add_argument("--root", choices=ROOTS, default="rh")
        if verb == "fetch":
            p.add_argument("--blind", action="store_true", help="Download only train.jsonl.gz")
        if verb in {"predict", "reproduce"}:
            p.add_argument(
                "--rebuilt",
                action="store_true",
                help="Check uncompressed content of local rebuilds",
            )
        if verb == "trace":
            p.add_argument("rank", type=int)
            p.add_argument(
                "--method", default="hybrid", choices=load("predictions.json")["predictions"]
            )
        if verb == "lookup":
            p.add_argument("name")
        if verb == "score":
            p.add_argument("file", type=Path)
        if verb == "sample":
            p.add_argument("--reveal", action="store_true", help="Show Lean names")
    args = parser.parse_args()
    if args.action == "verify":
        table(verify_report(), args.root)
    elif args.action == "trace":
        trace(args.method, args.rank, args.root)
    elif args.action == "sample":
        example = ROOT / "data/sample"
        graph = json.loads((example / "graph.json").read_bytes())
        labels = json.loads((example / "labels.json").read_bytes()) if args.reveal else {}
        for row in graph:
            label = labels.get(row["id"], row["id"])
            print(
                label,
                "uses",
                ", ".join(labels.get(i, i) for i in row["uses"]) or "no retained theorem",
            )
    elif args.action == "fetch":
        verify_freeze()
        for name in [TRAIN] if args.blind else FILES:
            print("Verified", fetch(args.data, name), flush=True)
    elif args.action == "predict":
        print(json.dumps(predict(args.data, args.rebuilt), indent=2))
    elif args.action == "reproduce":
        table(reproduce(args.data, args.rebuilt), "rh")
    elif args.action == "score":
        evaluate(args.data, json.loads(args.file.read_bytes()), args.root)
    elif args.action == "lookup":
        lookup(args.data, args.name)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, EOFError, subprocess.CalledProcessError) as error:
        sys.exit(f"mathatlas: {error}")
