"""Construct a sealed ranking input from the earlier atlas, disallow local and later work."""
import gzip, json, hashlib
from pathlib import Path

base = Path(__file__).resolve().parents[2] / "data"
assert json.loads((base/"export.json").read_text())["mathlib"]=="0df444a360eaa60ab8c11dca51a86af692955474"
labels = {}
with gzip.open(base/"declarations.jsonl.gz") as f:
    for r in map(json.loads, f):
        if r["path"].startswith("Mathlib/") and r["name"] != "RiemannHypothesis":
            labels[r["name"]] = r["id"]
allow = set(labels.values())
query = json.loads(Path("query.json").read_text())
data = {"query":sorted(labels[k] for k in query if k in labels),"focus":labels["riemannZeta"]}
Path("target.json").write_text(json.dumps(data)+"\n")
with gzip.open(base/"structure.jsonl.gz","rt") as f, gzip.GzipFile("train.jsonl.gz","wb",mtime=0,compresslevel=3) as out:
    for row in map(json.loads, f):
        if row['id'] not in allow:
            continue
        assert set(row)=={"id","symbols","uses","kind"}
        assert set(row["symbols"]+row["uses"]) <= allow
        out.write((json.dumps(row,separators=(",",":"))+"\n").encode())
print("Nodes",len(allow),"query features",len(data["query"]))
