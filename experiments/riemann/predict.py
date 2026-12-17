"""No labels, paths, metadata, timestamps or other datasets. Run in an isolated directory."""
from collections import Counter
from pathlib import Path
import math, json, gzip, heapq

def rank(s):
    return heapq.nsmallest(120,s,key=lambda i:(-s[i],i))

def merge(a,b):
    result=[]
    for i in range(max(len(a),len(b))):
        for l in a,b:
            if i<len(l) and l[i] not in result: result.append(l[i])
    return result

t=json.loads(Path("target.json").read_text())
q=set(t["query"])
rows={}
popular,focused,df=Counter(),Counter(),Counter()
with gzip.open("train.jsonl.gz","rt") as f:
    for r in map(json.loads,f):
        if r["kind"]=="theorem":
            rows[r["id"]]=(r["symbols"],r["uses"])
            popular.update(r["uses"])
            if t["focus"] in r["symbols"]: focused.update(r["uses"])
            df.update(r["symbols"])
assert len(rows)==251931
weights={i:math.log(len(rows)/v)**2 for i,v in df.items() if i not in rows and v<=2000}
def norm(s): return math.sqrt(sum(weights.get(x,0) for x in sorted(s))) or 1
z=norm(q)
scores={}
for i,(sig,uses) in rows.items():
    v=sum(weights.get(x,0) for x in sig if x in q)
    if v: scores[i]=v/(norm(sig)*z)
near=rank(scores)
votes=Counter()
for i in near[:20]:
    for j in rows[i][1]: votes[j]+=scores[i]
mixed=merge(near,rank(votes))
methods={"hybrid":mixed,"near":near,"votes":rank(votes),"popular":rank(popular),
         "zeta_popular":rank(focused),"hash":sorted(rows)[:50],
         "outside_zeta":[i for i in mixed if t["focus"] not in rows[i][0]]}
res={"training":len(rows),"positive_neighbors":len(scores),"active_features":sorted(q & weights.keys()),
     "predictions":{k:v[:50] for k,v in methods.items()}}
Path("predictions.json").write_text(json.dumps(res,indent=2)+"\n")
