"""Create a small induced theorem graph from the pinned training split."""

import argparse
import gzip
import json
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
SEEDS = {"riemannZeta_zero", "riemannZeta_one_sub", "riemannZeta_eq_completedRiemannZeta₀"}
OUT = BASE / "data/sample"


def build(folder):
    with gzip.open(folder / "labels.jsonl.gz") as f:
        names = {r["id"]: r["name"] for r in map(json.loads, f)}
    with gzip.open(folder / "train.jsonl.gz") as f:
        uses = {r["id"]: r["uses"] for r in map(json.loads, f) if r["kind"] == "theorem"}
    seeds = {i for i, n in names.items() if n in SEEDS}
    if len(seeds) != len(SEEDS):
        raise ValueError("Training labels do not contain the three sample roots")
    keep = seeds.union(*(uses[i] for i in seeds))
    graph = [{"id": i, "uses": sorted(keep.intersection(uses[i]))} for i in sorted(keep)]
    labels = {i: names[i] for i in sorted(keep)}
    OUT.mkdir(exist_ok=True)
    for part, obj in [("graph", graph), ("labels", labels)]:
        (OUT / f"{part}.json").write_text(
            json.dumps(obj, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    build(parser.parse_args().folder)
