"""Per-module diagnostics for Thermal on a cleanly built, pinned Lake project.
Run lake env python3 -IB /path/to/lint.py from its lean directory after lake build.
"""
import hashlib, os, subprocess, tempfile, tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
root = Path.cwd()
config = tomllib.loads((root/'lakefile.toml').read_text())
actual = subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
if actual != config['require'][0]['rev']: raise SystemExit('Incorrect Mathlib checkout')
print(subprocess.check_output(['lean','--version'], text=True).strip(), actual, flush=True)
paths = [str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
def check(f):
    with tempfile.TemporaryDirectory(prefix='lg-lint-') as d:
        path = Path(d)/f
        path.parent.mkdir(exist_ok=True)
        data = f.read_bytes()
        path.write_bytes(b"import Mathlib\n"+data+b'\n#lint\n#lint only unusedArguments\n')
        p = subprocess.run(['lean','-j2','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                           '-DmaxSynthPendingDepth=3',str(f)],cwd=d,env=env,text=True,capture_output=True)
        log = p.stdout + p.stderr
        ok = p.returncode == 0 and log.count('All linting checks passed!')==2
        print(str(f),hashlib.sha256(data).hexdigest(),'PASS' if ok else ('CHECK\n'+log),flush=True)
        return ok
files = sorted(Path('Thermal').glob('*.lean'))+[Path('Thermal.lean')]
with ThreadPoolExecutor(max_workers=2) as pool: checks=list(pool.map(check,files))
print(sum(checks),'of',len(files),'modules fully clean')
if not all(checks): raise SystemExit(1)
