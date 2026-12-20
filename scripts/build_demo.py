"""Refresh the public results or export the viewer with its artwork embedded."""

import argparse
import base64
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "experiments" / "riemann"
PAGE = ROOT / "docs" / "index.html"
BEGIN = '<script id="snapshot" type="application/json">\n'
END = "\n</script><!-- end snapshot -->"
ROOTS = {"rh": "riemannHypothesis", "grh": "LFunction_eq_zero_re"}
METHODS = ("hybrid", "near", "votes", "popular", "zeta_popular", "hash", "outside_zeta")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def project(summary, rows):
    """Keep one witness for each candidate per target and check the published scores."""
    labels, witnesses = {}, {}
    ranks = {method: {} for method in METHODS}

    def symbol(name):
        key = hashlib.sha256(("lean4:" + name).encode()).hexdigest()[:16]
        require(labels.setdefault(key, name) == name, "symbol ID collision")
        return key

    for row in rows:
        key = symbol(row["name"])
        method, rank = row["method"], row["rank"]
        require(key == row["id"], "unexpected theorem ID")
        require(method in ranks and rank not in ranks[method], "unexpected method or rank")
        ranks[method][rank] = key
        targets = {}
        for root, node in ROOTS.items():
            use = row[root]
            if use is None:
                continue
            chain = use["chain"]
            require(
                len(chain) >= 2 and chain[0] == node and chain[-1] == row["name"],
                "invalid witness endpoints",
            )
            module, line = use["caller_module"], use["caller_line"]
            require(re.fullmatch(r"\w+(?:\.\w+)*", module), "invalid module path")
            require(line is None or isinstance(line, int) and line > 0, "invalid line")
            require(use["direct_callers"] > 0, "invalid caller count")
            targets[root] = {
                "path": [symbol(name) for name in chain],
                "module": module,
                "line": line,
                "callers": use["direct_callers"],
            }
        require(witnesses.setdefault(key, targets) == targets, "inconsistent witnesses")

    rankings = {}
    for method, entries in ranks.items():
        require(set(entries) == set(range(1, 51)), "expected 50 ranks per method")
        ids = [entries[i] for i in sorted(entries)]
        require(len(set(ids)) == 50, "duplicate suggestion")
        rankings[method] = ids
        for root in ROOTS:
            scores = summary["results"][root]["controls"][method]
            for k in (10, 50):
                hits = sum(root in witnesses[key] for key in ids[:k])
                require(hits == scores[f"top{k}"], f"score mismatch for {root}/{method}/{k}")
    return {
        "training": summary["training"],
        "eligible": {r: summary["results"][r]["reachable_old_theorems"] for r in ROOTS},
        "labels": labels,
        "rankings": rankings,
        "witnesses": witnesses,
    }


def embed(page, obj):
    """Strict JSON and plain text DOM updates keep identifiers inert."""
    require(page.count(BEGIN) == page.count(END) == 1, "missing or repeated data marker")
    prefix, old = page.split(BEGIN)
    _, suffix = old.split(END)
    data = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return prefix + BEGIN + data.replace("<", r"\u003c") + END + suffix


def build():
    summary = json.loads((SOURCE / "results.json").read_text(encoding="utf-8"))
    with (SOURCE / "rankings.jsonl").open(encoding="utf-8") as rows:
        obj = project(summary, map(json.loads, rows))
    return embed(PAGE.read_text(encoding="utf-8"), obj)


def standalone(page):
    """Keep the full-size PNG out of the checked-in HTML and include it once per download."""
    for attr, name, mime in (("href", "favicon.svg", "svg+xml"), ("src", "mark.png", "png")):
        ref = f'{attr}="{name}"'
        require(page.count(ref) == 1, f"expected one reference to {name}")
        data = base64.b64encode(PAGE.with_name(name).read_bytes()).decode("ascii")
        page = page.replace(ref, f'{attr}="data:image/{mime};base64,{data}"')
    return page


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="fail if the viewer data is stale")
    mode.add_argument(
        "--standalone", action="store_true", help="export one offline HTML file in .cache"
    )
    args = parser.parse_args()
    output = build()
    if args.check:
        if PAGE.read_text(encoding="utf-8") != output:
            raise SystemExit("Viewer data has changed. Run python3 scripts/build_demo.py")
    elif args.standalone:
        dest = ROOT / ".cache" / "atemporal-math-infinity.html"
        dest.parent.mkdir(exist_ok=True)
        dest.write_bytes(standalone(output).encode("utf-8"))
        print(dest)
    else:
        PAGE.write_text(output, encoding="utf-8")
    print("Verified both targets across seven rankings in docs/index.html")


if __name__ == "__main__":
    main()
