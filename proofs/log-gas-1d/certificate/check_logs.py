"""Reads the logs of a run and decides, in exact rational arithmetic, whether they prove what the proof text needs.
     python3 check_logs.py DIRECTORY        last line: PASSED or FAILED
Only the Python standard library is used (fractions.Fraction); no floating point number enters a decision.

DIRECTORY/plan.txt lists the slices of the run (first four words: program region i n).
For each of the two programs, separately, the following is checked.
 1. COMPLETE: every slice of the plan has a log, the program ended with exit code 0, its END line is there and says OK,
    the numbers of boxes and nodes agree, no box is undecided, every tree is complete (accepted = splits+1),
    the slices 0..n-1 of every region are all there, and no log contains an unexpected line.
 2. TILING: the starting boxes that were certified (read from the logs, with exact end points) fill the rectangle of
    their region without a hole.
 3. EDGES: where a derivative was certified, the rectangle reaches the edge from which one integrates:
      dg+, topv+  (dG/dg>0): g=0 belongs to the rectangle;       dg-, topt- (dG/dg<0): g=1 belongs to it;
      yy (G_yy>0): y=0;      dgyy+: y=0 and g=0;    dgyy-: y=0 and g=1;
      topv+: in addition one and the same yref in all boxes, and yref <= lower end of the rectangle.
 4. COVER of part (A): the rectangles cover the closed unit square.  Hence G>0 on the whole open square 0<g<1, 0<y<1.
 5. COVER of part (B): the boxes with bound 0 (B0..) and with bound 1/10 (B1..) cover the closed unit square, each case
    is used only where its hypotheses hold, R_5<=1/2 is certified on [1/2,1], and the boxes with bound 1/10
    lie in the region 'slack' (G>=(8/100)g(1-g)y^2) and in the region 'final' (constants of the last step).
 6. Exact zeros used in 3: G(0,y)=0, G(1,y)=0, G(g,0)=G_y(g,0)=0, as polynomial identities over Q.
"""
import os, re, sys
from fractions import Fraction as Fr

HEX = r'(0x[01](?:\.[0-9a-f]+)?p[+-]\d+)'
BOX = re.compile(rf'BOX (arb|interval) (\w+) ([\w+-]+) {HEX} {HEX} {HEX} {HEX} (none|{HEX}) accepted=(\d+) splits=(\d+) undecided=(\d+) (OK|FAILED)')
END = re.compile(r'END (arb|interval) (\w+) (\d+) (\d+) boxes=(\d+) nodes=(\d+) undecided=(\d+) seconds=([\d.]+) (OK|FAILED)')
KIND_A = {'val', 'dg+', 'dg-', 'yy', 'dgyy+', 'dgyy-', 'topv', 'topv+', 'topt', 'topt-'}
KIND_B = {'B0small', 'B1small', 'B0gbig', 'B1gbig', 'B0closed'}
errors = []
def err(*a): errors.append(' '.join(map(str, a))); print('ERROR', *a)
def fr(s): return Fr(float.fromhex(s))             # exact: every double is a rational number; float.fromhex is exact here


def covers(rects, R):
    """Do the closed rectangles cover the closed rectangle R?  All end points cut R into cells; each open cell must lie in
    one rectangle.  Then the closed cells are covered too, because the rectangles are closed."""
    gs = sorted({R[0], R[1]} | {v for r in rects for v in r[:2] if R[0] < v < R[1]})
    ys = sorted({R[2], R[3]} | {v for r in rects for v in r[2:4] if R[2] < v < R[3]})
    ig = {v: k for k, v in enumerate(gs)}; iy = {v: k for k, v in enumerate(ys)}
    clip = lambda v, a, b: a if v < a else b if v > b else v
    done = [[False]*(len(ys)-1) for _ in range(len(gs)-1)]
    for r in rects:
        a, b = ig[clip(r[0], R[0], R[1])], ig[clip(r[1], R[0], R[1])]; c, d = iy[clip(r[2], R[2], R[3])], iy[clip(r[3], R[2], R[3])]
        for i in range(a, b):
            for j in range(c, d): done[i][j] = True
    miss = [(gs[i], gs[i+1], ys[j], ys[j+1]) for i in range(len(gs)-1) for j in range(len(ys)-1) if not done[i][j]]
    return miss


def read_log(path, prog, reg, i, n):
    """returns (boxes, nodes, seconds) or None"""
    if not os.path.isfile(path): err('missing log', path); return None
    lines = open(path).read().split('\n')
    if lines[-1] != '' or len(lines) < 4: err('incomplete log', path); return None
    lines = lines[:-1]
    if lines[-1] != 'EXIT 0': err('no exit code 0:', path, lines[-1]); return None
    m = END.fullmatch(lines[-2])
    if not m: err('no END line', path); return None
    if (m[1], m[2], int(m[3]), int(m[4])) != (prog, reg, i, n): err('END line of another slice', path); return None
    if m[9] != 'OK' or int(m[7]) != 0: err('slice not OK', path); return None
    out = []; nodes = 0
    for l in lines[:-2]:
        b = BOX.fullmatch(l)
        if not b: err('unexpected line', path, repr(l)); return None
        acc, spl, und = int(b[10]), int(b[11]), int(b[12])
        if (b[1], b[2]) != (prog, reg) or b[13] != 'OK' or und != 0 or acc != spl+1: err('box not certified', path, l); return None
        g0, g1, y0, y1 = (fr(b[k]) for k in (4, 5, 6, 7))
        if not (0 <= g0 < g1 <= 1 and 0 <= y0 < y1 <= 1): err('bad box', path, l); return None
        nodes += acc+spl; out.append((g0, g1, y0, y1, b[3], None if b[8] == 'none' else fr(b[8])))
    if len(out) != int(m[5]) or nodes != int(m[6]) or not out: err('numbers do not agree', path); return None
    return out, nodes, float(m[8])


def check_program(prog, plan, d):
    regs = {}
    for reg, i, n in plan: regs.setdefault(reg, []).append((i, n))
    print(f'\n== program {prog}\n{"region":10s} {"kind":9s} {"g from":>9s} {"to":>9s} {"y from":>9s} {"to":>9s} {"slices":>6s} {"start":>6s} {"boxes":>7s} {"sec":>7s}')
    R = []; tot = [0, 0, 0.]
    for reg, sl in regs.items():
        ns = {n for i, n in sl}; n = next(iter(ns))
        if len(ns) != 1 or sorted(i for i, _ in sl) != list(range(n)): err(prog, reg, 'slices missing or repeated'); continue
        bx = []; nodes = 0; sec = 0.; bad = False
        for i, _ in sl:
            r = read_log(os.path.join(d, f'{prog}_{reg}_{i}_{n}.log'), prog, reg, i, n)
            if r is None: bad = True; continue
            bx += r[0]; nodes += r[1]; sec += r[2]
        if bad: err(prog, reg, 'region not certified'); continue
        kinds = {b[4] for b in bx}; refs = {b[5] for b in bx}
        if len(kinds) != 1: err(prog, reg, 'mixed kinds'); continue
        kind = kinds.pop(); rc = (min(b[0] for b in bx), max(b[1] for b in bx), min(b[2] for b in bx), max(b[3] for b in bx))
        if len({b[:4] for b in bx}) != len(bx): err(prog, reg, 'box repeated')
        miss = covers(bx, rc)
        if miss: err(prog, reg, 'hole in the region', [tuple(map(float, m)) for m in miss[:3]]); continue
        need = {'dg+': rc[0] == 0, 'topv+': rc[0] == 0, 'dg-': rc[1] == 1, 'topt-': rc[1] == 1, 'yy': rc[2] == 0,
                'dgyy+': rc[2] == 0 and rc[0] == 0, 'dgyy-': rc[2] == 0 and rc[1] == 1, 'val': True, 'topv': True, 'topt': True, 'slack': rc[2] == 0,
                'B0small': rc[1] <= Fr(1, 2) and rc[3] <= Fr(3, 10), 'B1small': rc[1] <= Fr(1, 2) and rc[3] <= Fr(3, 10),
                'B0closed': rc[1] <= Fr(1, 2) and rc[2] >= Fr(27, 100), 'B0gbig': rc[0] >= Fr(1, 2), 'B1gbig': rc[0] >= Fr(1, 2),
                'R5': rc[0] >= Fr(1, 2), 'final': True}
        if kind not in need: err(prog, reg, 'unknown kind', kind); continue
        if not need[kind]: err(prog, reg, kind, 'edge or hypothesis missing'); continue
        if kind == 'topv+':
            if len(refs) != 1 or None in refs or not next(iter(refs)) <= rc[2]: err(prog, reg, 'yref is not fixed'); continue
        elif refs != {None}: err(prog, reg, 'yref not expected'); continue
        print(f'{reg:10s} {kind:9s} {float(rc[0]):9.5g} {float(rc[1]):9.5g} {float(rc[2]):9.5g} {float(rc[3]):9.5g} {n:6d} {len(bx):6d} {nodes:7d} {sec:7.1f}')
        R.append((kind, rc)); tot[0] += len(bx); tot[1] += nodes; tot[2] += sec
    print(f'total: {tot[0]} starting boxes, {tot[1]} boxes examined, {tot[2]:.0f} seconds of computing time')
    sq = (Fr(0), Fr(1), Fr(0), Fr(1)); show = lambda m: [tuple(map(float, x)) for x in m[:5]]
    m = covers([r for k, r in R if k in KIND_A], sq)
    if m: err(prog, '(A) uncovered:', show(m))
    else: print('(A) G>0: the regions cover the unit square and reach the edges')
    m = covers([r for k, r in R if k in KIND_B], sq)
    if m: err(prog, '(B) uncovered:', show(m))
    else: print('(B) X<=0 or X<=1/10: the regions cover the unit square')
    m = covers([(r[0], r[1], Fr(0), Fr(1)) for k, r in R if k == 'R5'], (Fr(1, 2), Fr(1), Fr(0), Fr(1)))
    if m: err(prog, 'R_5 uncovered:', show(m))
    else: print('(B) R_5<=1/2 on [1/2,1]')
    B1 = [r for k, r in R if k.startswith('B1')]
    for name in ('slack', 'final'):
        S = [r for k, r in R if k == name]; bad = [r for r in B1 if covers(S, r)]
        if bad: err(prog, f'bound 1/10 used outside the region {name}:', show(bad))
        else: print(f'    the boxes with bound 1/10 lie in the region {name}')


# ---- exact zeros of G -------------------------------------------------------------------------------------------------
def pmul(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    return r
def padd(*ps):
    r = [Fr(0)]*max(map(len, ps))
    for p in ps:
        for i, x in enumerate(p): r[i] += x
    return r
def ps(c, p): return [Fr(c)*x for x in p]
def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
def poch(a, n):
    r = Fr(1)
    for k in range(n): r *= a+k
    return r
def fact(n): return poch(Fr(1), n)
def F_poly(a, b, c, N=8): return trim([poch(Fr(a), m)*poch(Fr(b), m)/(poch(Fr(c), m)*fact(m)) for m in range(N)])     # terminating F(a,b;c;y)

def zeros():
    h = Fr(1, 2); one = [Fr(1)]
    # g=0: v=1, J=1, ehat=1, and M=1 because (-g)_n=0 for n>=1, F(0,0;1;y)=1.   G=2log(4/4)-3log(2/2)-0.
    ok0 = F_poly(0, 0, 1) == one and all(poch(Fr(0), n) == 0 for n in range(1, 8))
    # g=1: v=(1-y)^2, J=F(-2,-2;1;y), ehat=(rho1^2+rho2^2)/2=(1-p)+(y-p), M=F(-2,-1;2;y)+4 p F(-2,0;3;y), terms n>=2 vanish.
    # With p=y/(2(1+y)):  G=0 <=> ((v+3J)/4)^2 (1-p)(1+2y) = (E/2)^3 (1+y)^2.   Multiply by 8(1+y)^3; q:=2(1+y)p=y.
    J = F_poly(-2, -2, 1); N = ps(Fr(1, 4), padd([1, -2, 1], ps(3, J)))
    c1 = poch(Fr(-1), 1)**2*poch(Fr(4), 1)/(poch(h, 1)*poch(Fr(2), 1)); M0 = F_poly(-2, -1, 2)
    y1 = [Fr(1), Fr(1)]                                                                # 1+y
    E = padd(pmul(ps(2, y1), padd(y1, M0)), ps(c1-2, [0, 1]))                          # 2(1+y)(ehat+M)
    lhs = ps(8, pmul(pmul(N, N), pmul(pmul(pmul(y1, y1), ps(h, [2, 1])), [1, 2])))     # 1-p=(2+y)/(2(1+y))
    rhs = ps(Fr(1, 8), pmul(pmul(E, pmul(E, E)), pmul(y1, y1)))                        # (E/2)^3 -> E^3/(8*8(1+y)^3), times 8(1+y)^3
    ok1 = trim(padd(lhs, ps(-1, rhs))) == [] and F_poly(-2, 0, 3) == one and all(poch(Fr(-1), n) == 0 for n in range(2, 8))
    # order y^1 at y=0, p=y/2+..:  G_y(g,0)=2(v'+3J')/4-3(ehat'+M')/2-g Z'.  Times (g+1) it is a polynomial in g of degree <=4,
    # so it is 0 if it vanishes at 12 points.   (Order y^0: v=J=ehat=M=1, Z=0, so G(g,0)=0.)
    def Gy(g):
        v1 = -2*g; J1 = (2*g)*(2*g); e1 = (-g)*(h-g)/h+(-g)*g/h*h; M1 = (-2*g)*(-g)/(g+1)+g*g*(3*g+1)/(h*(g+1))*h; Z1 = 2*g+h-2*g
        return 2*(v1+3*J1)/4-3*(e1+M1)/2-g*Z1
    ok2 = all(Gy(Fr(k, 13)) == 0 for k in range(1, 13))
    for ok, s in ((ok0, 'G(0,y)=0'), (ok1, 'G(1,y)=0'), (ok2, 'G(g,0)=G_y(g,0)=0')):
        if ok: print('exact identity', s, 'verified')
        else: err('exact identity', s)


def main(d):
    plan = {}
    for l in open(os.path.join(d, 'plan.txt')):
        w = l.split()
        if w: plan.setdefault(w[0], []).append((w[1], int(w[2]), int(w[3])))
    if set(plan) != {'arb', 'interval'}: err('the plan must contain both programs')
    zeros()
    for prog in sorted(plan): check_program(prog, plan[prog], d)


if __name__ == '__main__':
    try: main(sys.argv[1])
    except Exception as e: err('exception', type(e).__name__, e)
    print(); print(len(errors), 'errors'); print('FAILED' if errors else 'PASSED'); sys.exit(1 if errors else 0)
