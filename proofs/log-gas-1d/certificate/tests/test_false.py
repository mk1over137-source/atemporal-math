"""Test (not part of the proof): false or borderline statements must NOT be certified by either program.
     python3 tests/test_false.py BINDIR      (BINDIR contains the compiled partA and partB)"""
import os, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'arb'))
from flint import arb
import partA as A, partB as B
from run_slice import tree
BIN = sys.argv[1]; bad = 0
# (what, program, kind, box, Arb certifier)
T = [
 ('G>0 on a box that touches y=0 (G=0 there)',        'partA', 'val',     (.3, .3001, 0., .0001), A.val),
 ('G>0 on a box that touches g=0 (G=0 there)',        'partA', 'val',     (0., .001, .4, .401), A.val),
 ('G>0 on a box that touches g=1 (G=0 there)',        'partA', 'val',     (.999, 1., .4, .401), A.val),
 ('dG/dg>0 in the middle, where it changes sign',     'partA', 'dg+',     (.2, .8, .4, .5),    A.dg(1)),
 ('dG/dg<0 near g=0',                                 'partA', 'dg-',     (0., .1, .4, .5),    A.dg(-1)),
 ('G_yy>0 on a box that touches g=0',                 'partA', 'yy',      (0., .001, 0., .001), A.gyy(0, 1)),
 ('G_yy/2>(8/100)g(1-g) at g=.9 (false)',             'partA', 'slack',   (.88, .92, .0, .3),  A.slack),
 ('X<0 at g=.35, small y (false, X is about .02)',    'partB', 'B0small', (.345, .355, 0.01, .02),  B.certB('small', arb(0))),
 ('X<0 on [.5,.55]x[0,.3], bound 0 instead of 1/10',  'partB', 'B0gbig',  (.5, .51, 0., .02),  B.certB('gbig', arb(0))),
]
for what, prog, kind, b, f in T:
    acc, spl, und = tree(f, b)
    r = subprocess.run([f'{BIN}/{prog}', 'x', kind, *map(repr, b), '1', '1', '0', '1'], capture_output=True, text=True)
    ok = und > 0 and r.returncode == 1 and r.stdout.rstrip().endswith('FAILED'); bad += not ok
    print(f'{what:52s} Arb: {"not certified" if und else "CERTIFIED"}   interval: {"not certified" if r.returncode else "CERTIFIED"}')
print('test of false statements:', 'OK' if not bad else 'NOT OK'); sys.exit(1 if bad else 0)
