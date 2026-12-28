"""Inspect full types, including private declarations, and their transitive axioms.

Run with lake env python3 -IB audit.py after building the project. Each diagnostic
copy is identical to its production source up to the appended check commands.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib, os, re, subprocess, tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(str(Path(p).resolve())
    for p in os.environ["LEAN_PATH"].split(os.pathsep) if p)
sources = sorted(Path("Thermal").glob("*.lean"))
def names(data):
    stack = []
    decl = re.compile(r"^(?:private |noncomputable )*(?:abbrev|def|theorem|lemma|instance|structure) ([^\s(:]+)")
    in_structure = None
    for line in re.sub(r"/-.*?-/", "", data, flags=re.S).splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        elif line.startswith("section "):
            stack.append("")
        elif line.startswith("end "):
            stack.pop()
        if line and not line.startswith(" "):
            in_structure = None
        m = decl.match(line)
        if m:
            name = ".".join(s for s in stack + [m[1]] if s)
            yield name
            if line.startswith("structure "):
                in_structure = name
        if in_structure:
            field = re.match(r"^  ([^\s/]+) (?:[:(])", line)
            if field:
                yield in_structure + "." + field[1]
def check(path):
    data = path.read_text()
    decls = list(names(data))
    if not decls or len(set(decls)) != len(decls):
        raise ValueError((path, decls))
    with tempfile.TemporaryDirectory(prefix="thermal-audit-") as tmp:
        f = Path(tmp) / path
        f.parent.mkdir(exist_ok=True)
        f.write_text(data + "\n" + "".join(f"#check @{n}\n#print axioms {n}\n" for n in decls))
        run = subprocess.run(["lean", "-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-DmaxSynthPendingDepth=3", "-DwarningAsError=true", str(path)], cwd=tmp, env=env,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms", run.stdout)
    used = {a.strip() for text in reports for a in text.split(",") if a.strip()}
    ok = run.returncode == 0 and len(reports) == len(decls) and used <= ALLOWED
    return ok, len(decls), (f"{path} {hashlib.sha256(data.encode()).hexdigest()} "
        f"{len(decls)} declarations and fields {len(reports)} reports {sorted(used)} "
        f"{'PASS' if ok else 'FAILED'}\n" + run.stdout)
with ThreadPoolExecutor(max_workers=3) as pool:
    results = list(pool.map(check, sources))
for ok, n, msg in results:
    print(msg)
if not all(r[0] for r in results):
    raise SystemExit(1)
print(sum(r[1] for r in results), "type and axiom checks passed across", len(results), "source modules")
