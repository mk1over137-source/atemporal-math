"""Tests (not part of the proof): the enclosures of both programs contain high precision values computed with mpmath.
   python3 tests/test_enclosures.py SEED NUMBER BINDIR      (BINDIR contains the compiled partA and test_interval)
Few terms and fat boxes are used on purpose, so that the tail bounds matter."""
import os, random, subprocess, sys
sys.path[:0] = [os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'arb'), os.path.dirname(os.path.abspath(__file__))]
from ref import mp, G, Gcoef, X, M, E
import partA as A, partB as B
from series import Gfun, hyper, Mfun, ehat_series, ehat_closed, NoBound
from jet import Alg, arb
seed, N, BIN = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
R = random.Random(seed); bad = 0; cnt = dict(arbA=0, arbTop=0, intA=0, both=0, arbB=0, skipped=0)

def m(x): return mp.mpf(x.str(30, radius=False))
def inside(c, v, tol=1e-11): return m(c.lower())-tol <= v <= m(c.upper())+tol
def report(*a):
    global bad
    bad += 1; print('NOT CONTAINED', *a)

for tr in range(N):
    # ---- G and its derivatives, both programs on the same box
    small = R.random() < .3; w = R.choice([0, 1e-4, 1e-2]); g0 = R.uniform(.01, .98-w); y0 = R.uniform(.001, .2) if small else R.uniform(.13, .97-w)
    g1, y1 = g0+w, y0+w; gp = mp.mpf(g0)+(mp.mpf(g1)-mp.mpf(g0))*R.random(); yp = mp.mpf(y0)+(mp.mpf(y1)-mp.mpf(y0))*R.random()
    idx = [(i, j) for i in range(2) for j in range(3)]; h2 = .2 if small else (1-y1)/2
    al = Alg(idx, .05, h2); g, y = al.var(A.ball(g0, g1), A.ball(y0, y1)); K = R.choice([6, 12, 60]); Nn = R.choice([4, 8, 20]); mode = 'ser' if small or R.random() < .5 else 'cl'
    ref = {e: Gcoef(gp, yp, *e) for e in idx}; D = None
    try: D = Gfun(g, y, K, Nn, mode)
    except NoBound: cnt['skipped'] += 1
    if D is not None:
        for e in idx:
            cnt['arbA'] += 1
            if not inside(D[e], ref[e]): report('arb', g0, y0, w, K, Nn, mode, e, ref[e], D[e])
    out = subprocess.run([BIN+'/partA', 'box', repr(g0), repr(g1), repr(y0), repr(y1), '1', '2', repr(R.choice([1e-2, 1e-4, 1e-9])), '.2' if small else '0'], capture_output=True, text=True).stdout.split('\n')
    if out[-2] != 'ERR 0': cnt['skipped'] += 1
    else:
        for l in out[:-2]:
            i, j, a, b = l.split(); e = (int(i), int(j)); a, b = float.fromhex(a), float.fromhex(b); cnt['intA'] += 1
            if not a-1e-11 <= ref[e] <= b+1e-11: report('interval', g0, y0, w, e, ref[e], a, b)
            if D is not None:                       # both programs must overlap (rigorous balls, no tolerance)
                cnt['both'] += 1
                if not arb(a).union(arb(b)).overlaps(D[e]): report('programs disjoint', g0, y0, w, e)
    # ---- y near 1: M, J, true v, G and dG/dg, dG^2 (jets in g only)
    w = R.choice([0, 1e-3]); g0 = R.uniform(.6, .99-w); y0 = R.uniform(.98, .998); g1, y1 = g0+w, y0+w
    al = Alg([(0, 0), (1, 0), (2, 0)], .05, 0); g, _ = al.var(A.ball(g0, g1), arb(0)); gp = mp.mpf(g0)+(mp.mpf(g1)-mp.mpf(g0))*R.random(); yp = mp.mpf(y0)+(mp.mpf(y1)-mp.mpf(y0))*R.random()
    D = A.Gv(g, A.vjet(al, g0, y0), *A.pieces(g, A.ball(y0, y1)))
    for i in range(3):
        cnt['arbTop'] += 1
        if not inside(D[(i, 0)], Gcoef(gp, yp, i, 0)): report('top', g0, y0, w, i, D[(i, 0)])
    # ---- part (B): the bound returned must be above X.  X_below is called with bounds just above/below the true value
    for case in ('small', 'closed', 'gbig'):
        w = R.choice([1e-6, 1e-3]); g0 = R.uniform(.5, .97) if case == 'gbig' else R.uniform(.02, .49); y0 = R.uniform(.02, .29) if case == 'small' else R.uniform(.3, .95); s = R.uniform(.02, .9)
        g1, y1 = g0+w, y0+w; gp = mp.mpf(g0)+mp.mpf(w)*R.random(); yp = mp.mpf(y0)+mp.mpf(w)*R.random(); pp = (s+mp.mpf(w)*R.random())*yp
        gb, yb = A.ball(g0, g1), A.ball(y0, y1); co, GG = B.coeffs(gb, yb, g0, g1, y0, y1, case, R.choice(['sum', 'mono'])); t = B.tail5(gb, yb) if case == 'small' else arb(0)
        v = X(gp, yp, pp); cnt['arbB'] += 1
        if B.X_below(gb, yb, A.ball(s, s+w)*yb, co, GG, t, arb(mp.nstr(v-1e-9, 25))): report('X', case, g0, y0, s, w)
print('seed', seed, cnt, 'bad', bad)
sys.exit(1 if bad else 0)
