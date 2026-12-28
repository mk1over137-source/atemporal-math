"""Certifiers for part (A) of the proof:  G(g,y) > 0 on the open square 0<g<1, 0<y<1, and
G >= (8/100) g(1-g) y^2 for .1<=g<=.55, 0<=y<=.3.

Exact zeros of G (checked in exact arithmetic by check_logs.py):  G(0,y)=0, G(1,y)=0, G(g,0)=G_y(g,0)=0.
Near these edges G itself cannot be separated from 0, so a derivative is certified instead:
   dG/dg>0 near g=0,  dG/dg<0 near g=1,  G_yy>0 near y=0,  +-d/dg G_yy>0 in the two corners at y=0.

Every certifier is a function f(g0,g1,y0,y1) that returns True only if the stated inequality holds for all points of the
closed box [g0,g1]x[y0,y1].  Otherwise it returns 'g' or 'y', the direction in which the box is split.
All use the mean value form: value at the midpoint (thin jets) minus sup|derivative| times the half width (jets over the
box).  Half widths are bounded from above in ball arithmetic by hw().
"""
from math import log
from series import *


def ball(a, b): return arb(a).union(arb(b))

def hw(a, b):
    """upper bound of the distance from the midpoint used, the float c=(a+b)/2, to a and to b"""
    c = (a+b)/2; u = (arb(b)-c).upper(); v = (arb(c)-a).upper(); return u if u >= v else v

def params(yu, h2, tol=1e-9):
    """numbers of terms (K,Nn).  Heuristic; any choice is valid, a bad one only gives wide balls."""
    ny = min(float(yu)+h2, 0.99999); K = int(log(tol)/log(ny))+4; K = max(12, min(K, 400))
    np = ny/2; Nn = int(log(tol)/log(np))+3; return K, max(8, min(Nn, 40))


def val(g0, g1, y0, y1):
    """G > 0.   Mean value form in (g,y).  Tails: hyper, Mfun, ehat_series (y1<=.6) or ehat_closed."""
    gc = (g0+g1)/2; yc = (y0+y1)/2; mode = 'ser' if y1 <= 0.6 else 'cl'
    A0 = Alg([(0, 0)], 0, 0); K, N = params(yc, 0); g, y = A0.var(arb(gc), arb(yc)); G0 = Gfun(g, y, K, N, mode).c[0]
    h2 = (1-y1)/2; A = Alg([(0, 0), (1, 0), (0, 1)], 0.05, h2); K, N = params(y1, h2)
    g, y = A.var(ball(g0, g1), ball(y0, y1)); D = Gfun(g, y, K, N, mode)
    dg = D[(1, 0)].abs_upper()*hw(g0, g1); dy = D[(0, 1)].abs_upper()*hw(y0, y1)
    if G0-dg-dy > 0: return True
    return 'g' if dg > dy else 'y'


def dg(sign):
    """sign*dG/dg > 0.  sign=+1 near g=0: with G(0,y)=0 this gives G>0.  sign=-1 near g=1: with G(1,y)=0, G>0.
    Mean value form for dG/dg; coefficient (2,0) is G_gg/2, coefficient (1,1) is G_gy.  Tails as in val."""
    def f(g0, g1, y0, y1):
        gc = (g0+g1)/2; yc = (y0+y1)/2; mode = 'ser' if y1 <= 0.6 else 'cl'
        A0 = Alg([(0, 0), (1, 0)], 0.05, 0); K, N = params(yc, 0)
        g, y = A0.var(arb(gc), arb(yc)); G0 = Gfun(g, y, K, N, mode)[(1, 0)]
        h2 = (1-y1)/2; A = Alg([(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)], 0.05, h2); K, N = params(y1, h2)
        g, y = A.var(ball(g0, g1), ball(y0, y1)); D = Gfun(g, y, K, N, mode)
        dg = 2*D[(2, 0)].abs_upper()*hw(g0, g1); dy = D[(1, 1)].abs_upper()*hw(y0, y1)
        if sign*G0-dg-dy > 0: return True
        return 'g' if dg > dy else 'y'
    return f


def gyy(k, sign):
    """k=0: G_yy > 0;  with G(g,0)=G_y(g,0)=0 this gives G>0 (the region must reach down to y=0).
    k=1: sign*d/dg G_yy > 0;  with G_yy(0,y)=0 (sign=+1) or G_yy(1,y)=0 (sign=-1) this gives G_yy>0, then G>0.
    Mean value form for the coefficient (k,2).  Series at y in a ball around 0 are regular (mode 'ser'); there is no
    division by y anywhere."""
    h2 = 0.3
    A0 = Alg([(i, j) for i in range(k+1) for j in range(3)], 0.05, h2)
    A = Alg([(i, j) for i in range(k+2) for j in range(4) if not (i == k+1 and j == 3)], 0.05, h2)
    def f(g0, g1, y0, y1):
        gc = (g0+g1)/2; yc = (y0+y1)/2
        K, N = params(yc, h2); g, y = A0.var(arb(gc), arb(yc)); c = sign*Gfun(g, y, K, N, 'ser')[(k, 2)]
        K, N = params(y1, h2); g, y = A.var(ball(g0, g1), ball(y0, y1)); D = Gfun(g, y, K, N, 'ser')
        dg = (k+1)*D[(k+1, 2)].abs_upper()*hw(g0, g1); dy = 3*D[(k, 3)].abs_upper()*hw(y0, y1)
        if c-dg-dy > 0: return True
        return 'g' if dg > dy else 'y'
    return f


def slack(g0, g1, y0, y1):
    """G_yy/2 > (8/100) g(1-g).  With G(g,0)=G_y(g,0)=0, Taylor's formula gives G >= (8/100) g(1-g) y^2."""
    h2 = 0.25; gc = (g0+g1)/2; yc = (y0+y1)/2
    A0 = Alg([(0, 0), (0, 1), (0, 2)], 0, h2); K, N = params(yc, h2)
    g, y = A0.var(arb(gc), arb(yc)); c = Gfun(g, y, K, N, 'ser')[(0, 2)]
    A = Alg([(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)], 0.05, h2); K, N = params(y1, h2)
    g, y = A.var(ball(g0, g1), ball(y0, y1)); D = Gfun(g, y, K, N, 'ser')
    dg = D[(1, 2)].abs_upper()*hw(g0, g1); dy = 3*D[(0, 3)].abs_upper()*hw(y0, y1)
    if c-dg-dy > arb(2)/25*ball(g0, g1)*(1-ball(g0, g1)): return True
    return 'g' if dg > dy else 'y'


# ---------------------------------------------------------------------------------------------------------------
# y near 1.  v=(1-y)^{2g} is not smooth at y=1, but all other pieces have convergent series up to y=1 (Gauss tail).
# The jets are in g only; y is a constant in the ball [y0,y1], y1<=1, so each statement holds for every fixed y.
KT = 400

def pieces(g, Y):
    y = g.A.const(Y); p = pt(g, y); M = Mfun(g, y, p, KT, 32); J = hyper(-2*g, -2*g, g.A.const(1), y, KT)
    l2 = ((1-p).sqrt()+(y-p).sqrt()).log()
    return M, J, l2, Zfun(g, y, p)

def Gv(g, v, M, J, l2, Z):
    """G with v as a separate variable; ehat=(v rho^{-2g}+rho^{2g})/2, rho=exp(l2)"""
    e = (v*(-2*g*l2).exp()+(2*g*l2).exp())*(arb(1)/2)
    return 2*((v+3*J)*(arb(1)/4)).log()-3*((e+M)*(arb(1)/2)).log()-g*Z

def mono(g, M, J, l2):
    """Gv is non-increasing in v for all v>=0.   dGv/dv = 2/(v+3J) - (3/2)rho^{-2g}/(ehat+M) <= 0
    <=>  v rho^{-2g}+rho^{2g}+2M <= (3/2)rho^{-2g}(v+3J)   <==   2 rho^{4g}+4M rho^{2g} <= 9J."""
    r = (2*g*l2).exp(); return (9*J-2*r*r-4*M*r).c[0] > 0

def top_val(g0, g1, y0, y1):
    """G > 0.  By mono, G(g,y) >= Gv with v replaced by its upper bound (1-y0)^{2g} on the box.  Mean value form in g."""
    return _top_v(g0, g1, y0, y1, y0, 0)

def top_dg(yref):
    """d/dg Gv > 0 with v frozen as (1-yref)^{2g}, near g=0.  At g=0: v=1 and Gv=G=0 for every y.
    So Gv(g,y)>0 for g>0, and G>=Gv by mono, because (1-y)^{2g} <= (1-yref)^{2g} for y>=yref.
    The integration runs over the whole path from 0 to g with y fixed, so yref must be ONE number for the whole region.
    It is a parameter of the certifier, it is not taken from the box, and it is written to the log."""
    def f(g0, g1, y0, y1):
        if not yref <= y0: raise ValueError('yref must not exceed the lower end of the box')
        return _top_v(g0, g1, y0, y1, yref, 1)
    return f

def _top_v(g0, g1, y0, y1, yref, k):
    gc = (g0+g1)/2; Y = ball(y0, y1); res = []
    for (gb, deg) in ((arb(gc), k), (ball(g0, g1), k+1)):
        A = Alg([(i, 0) for i in range(deg+1)], 0.04, 0); g, _ = A.var(gb, arb(0)); M, J, l2, Z = pieces(g, Y)
        if deg == k+1 and not mono(g, M, J, l2): return 'g' if (g1-g0) > (y1-y0) else 'y'
        v = (2*g*(1-arb(yref)).log()).exp(); res.append(Gv(g, v, M, J, l2, Z)[(deg, 0)])
    c, d = res; d = (k+1)*d.abs_upper()*hw(g0, g1)
    if c-d > 0: return True
    return 'g' if d > c.rad() else 'y'

def vjet(A, g0lo, y0):
    """g-jet of v=x^{2g}, x=1-y in [0,x1], x1=1-y0, for all g>=g0lo>=1/2.  Coefficient k is x^{2g}(2 log x)^k/k!.
    |.| is increasing in x as long as |log x| > k/(2g); this holds for k<=2 since |log x1|>2.  It is decreasing in g.
    So the coefficient lies between 0 and (sign (-1)^k) x1^{2 g0lo}(2|log x1|)^k/k!."""
    x1 = 1-arb(y0); need(x1 > 0 and x1.log() < -2 and g0lo >= 0.5 and A.deg <= 2, 'conditions of vjet')
    c = []; f = 1
    for k in range(A.deg+1):
        if k: f *= k
        m = (x1**(2*arb(g0lo)))*(2*x1.log().abs_upper())**k/f
        c.append(arb(0).union(m) if k % 2 == 0 else arb(0).union(-m))
    return Jet(A, c)

def top_true(k):
    """k=0: G > 0;  k=1: dG/dg < 0 near g=1 (then G>0 because G(1,y)=0).  True v, enclosed by vjet.  y1=1 is allowed."""
    sign = -1 if k else 1
    def f(g0, g1, y0, y1):
        gc = (g0+g1)/2; Y = ball(y0, y1); res = []
        for (gb, deg, lo) in ((arb(gc), k, gc), (ball(g0, g1), k+1, g0)):
            A = Alg([(i, 0) for i in range(deg+1)], 0.05, 0); g, _ = A.var(gb, arb(0)); M, J, l2, Z = pieces(g, Y)
            res.append(Gv(g, vjet(A, lo, y0), M, J, l2, Z)[(deg, 0)])
        c, d = res; c = sign*c; d = (k+1)*d.abs_upper()*hw(g0, g1)
        if c-d > 0: return True
        return 'g' if d > c.rad() else 'y'
    return f
