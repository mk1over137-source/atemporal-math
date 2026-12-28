"""Certifiers for part (B) of the proof.   f(p)=L^{1-g}E(y,p),  0<=p<=y,   L=3-(1-4g)y-l p,  l=(1-4g)+4g(1-g)y.

Statement:  X := f''/(g(1-g)L^{1-g}) <= 0 for all g,y,p, except for .1<=g<=.55, y<=.3 where X <= 1/10.

Formula used (proof text, DETAILS (B)):   r=l/L, z=r p, |z|<=1 (proved by hand),
   d_n=Fe_n-R_n FM_n,  Fe_n=F(n-g,1/2-g;n+1/2;y),  FM_n=F(-2g,n-g;n+g+1;y),  e_0=Fe_0+FM_0,
   R_n=(n+3g)/(n+g) prod_{k=1}^{n-1}(1-4g^2/(k+g)^2),  gam_n=(1+g)_{n-1}(2-g)_{n-2}/((1/2)_n n!),
   X = -r^2 e_0 + g d_1 r(4+2 g z) - g sum_{n>=2} gam_n d_n p^{n-2} br_n,   br_n=n(n-1)-2(1-g)n z-g(1-g)z^2.
   br_n>=0 for n>=3 (by hand from |z|<=1).
Terms n>=5:  dropped where d_n>=0 is proved by hand, i.e.
     case 'closed'  g<=1/2, y>=.3   (needs (n+g+1)/((n+g)(n-g))<=.3 for n>=5; worst case n=5, g=1/2: .2627)
     case 'gbig'    g>=1/2          (needs R_5<=1/2 on [1/2,1]: certifier R5 below)
   and bounded by tail5 in
     case 'small'   g<=1/2, y<=.3.
So on each box in (g,y) an upper bound of X is computed for p=s*y, s in [0,1] split into intervals.
"""
from jet import *
from series import ub, gauss_tail
from partA import ball
H = arb(1)/2


def ser(a, b, c, y, K):
    """F(a,b;c;y), 0<=y<=1, for real balls: terms m=0..K, rest by the tail lemma gauss_tail (na,nb upper ends, nc lower end)."""
    t = arb(1); s = arb(1)
    for m in range(K): t = t*(a+m)*(b+m)/((c+m)*(m+1))*y; s = s+t
    need(a+K > 0 and b+K > 0, 'signs')
    yu = y.upper()
    if yu > 1 and yu <= arb(1)+arb(2)**-20: yu = arb(1)        # true y<=1, see ynorm in series.py
    best = gauss_tail(t.abs_upper(), K, ub(a), ub(b), arb(c).lower(), yu)
    need(best.is_finite(), 'tail not finite')
    return s+arb(0, best)

def partial(a, b, c, y, K):
    """partial sum m=0..K of F(a,b;c;y).  For a>=0,b>=0,c>0,y>=0 all terms are >=0, so this is a LOWER bound."""
    t = arb(1); s = arb(1)
    for m in range(K): t = t*(a+m)*(b+m)/((c+m)*(m+1))*y; s = s+t
    return s

def Rn(g, n):
    r = (n+3*g)/(n+g)
    for k in range(1, n): r = r*(1-(2*g/(k+g))**2)
    return r

def gam(g, n):
    r = arb(1)
    for k in range(n-1): r = r*(1+g+k)
    for k in range(n-2): r = r*(2-g+k)
    for k in range(n): r = r/((H+k)*(k+1))
    return r


def coeffs(g, y, g0, g1, y0, y1, case, low34):
    """Returns ([ (e_0, g d_1, [g d_2,g d_3,g d_4]) , ...], [gam_2,gam_3,gam_4]).
    Case 'closed': with u=(1+sqrt y)^{2g}, v=(1-sqrt y)^{2g}
        Fe_0=(u+v)/2,  gFe_1=(u-v)/(4 sqrt y),  gFe_2=(3/(4(1-g^2)))[(1+y)(u-v)/(4y^{3/2})-g(u+v)/(2y)].
      X is affine in v, so it is enough to bound it at the two ends of an interval that contains v:
      v is decreasing in y and in g, hence between its values at (g1,y1) and (g0,y0).  One coefficient set for each end.
      For d_3,d_4 a lower bound suffices, because gam_n p^{n-2} br_n >= 0:
        low34='sum':  partial sums of Fe_3, Fe_4 (terms >=0 as g<=1/2);   low34='mono':  Fe_4>=Fe_3>=Fe_2 (termwise, g<=1/2)."""
    K = 60
    M0 = ser(-2*g, -g, g+1, y, K)
    FM = [None]+[ser(-2*g, n-g, n+g+1, y, K) for n in range(1, 5)]; R = [None]+[Rn(g, n) for n in range(1, 5)]
    G = [gam(g, n) for n in (2, 3, 4)]
    if case == 'closed':
        sy = y.sqrt(); u = (2*g*(1+sy).log()).exp(); a0, a1, b0, b1 = map(arb, (g0, g1, y0, y1))
        vhi = (2*a0*(1-b0.sqrt()).log()).exp() if g0 > 0 else arb(1)
        vlo = (2*a1*(1-b1.sqrt()).log()).exp() if y1 < 1 else arb(0)
        if low34 == 'sum': Fe3 = partial(3-g, H-g, arb(7)/2, y, 12); Fe4 = partial(4-g, H-g, arb(9)/2, y, 12)
        out = []
        for v in (vlo, vhi):
            e0 = H*(u+v)+M0; gd1 = (u-v)/(4*sy)-g*R[1]*FM[1]
            gFe2 = ((1+y)*(u-v)/(4*y*sy)-g*(u+v)/(2*y))*3/(4*(1-g*g))
            a3, a4 = (g*Fe3, g*Fe4) if low34 == 'sum' else (gFe2, gFe2)
            out.append((e0, gd1, [gFe2-g*R[2]*FM[2], a3-g*R[3]*FM[3], a4-g*R[4]*FM[4]]))
        return out, G
    KK = 60 if case == 'gbig' else 40
    Fe = [ser(n-g, H-g, arb(n)+H, y, KK) for n in range(0, 5)]
    return [(Fe[0]+M0, g*(Fe[1]-R[1]*FM[1]), [g*(Fe[n]-R[n]*FM[n]) for n in (2, 3, 4)])], G


def tail5(g, y):
    """Case 'small' (g<=1/2, y<=.3): upper bound of the terms n>=5 of X.
    d_n>=-2g/n (Fe_n>=1, FM_n<=1, R_n<=1+2g/(n+g)), br_n<=n(n-1)+2n=n(n+1), p<=y, so term n <= 2g^2 gam_n (n+1) y^{n-2}.
    gam_{n+1}/gam_n=(n+g)(n-g)/((n+1/2)(n+1))<=1 and (n+2)/(n+1)<=7/6:  sum <= 2g^2 gam_5 6 y^3/(1-7y/6)."""
    gu = arb(g.upper()); yu = arb(y.upper()); q = yu*7/6; need(q < 1, 'q')
    return ub(2*gu*gu*gam(g, 5).upper()*6*yu**3/(1-q))


def X_below(g, y, p, co, G, tail, bound):
    """True only if X+tail < bound (bound 0 or 1/10) for every coefficient set, on the whole box."""
    l = (1-4*g)+4*g*(1-g)*y; L = 3-(1-4*g)*y-l*p; r = l/L; z = r*p
    for e0, gd1, gd in co:
        X = -r*r*e0+gd1*r*(4+2*g*z)
        for k, n in enumerate((2, 3, 4)):
            br = n*(n-1)-2*(1-g)*n*z-g*(1-g)*z*z
            if n >= 3 and not br >= 0:                                    # true value is >=0
                br = arb(0) if br.upper() <= 0 else arb(0).union(arb(br.upper()))
            X = X-G[k]*gd[k]*p**k*br
        if not X+tail < bound: return False
    return True


def certB(case, bound, low34='sum', ns=8):
    """Certifier: X < bound on the box, all p in [0,y].  p=s*y; [0,1] is cut into ns intervals, each bisected up to twice."""
    def f(g0, g1, y0, y1):
        g = ball(g0, g1); y = ball(y0, y1)
        if case == 'closed' and not (g1 <= 0.5 and y0 >= 0.3): raise ValueError('case closed')
        if case == 'gbig' and not g0 >= 0.5: raise ValueError('case gbig')
        if case == 'small' and not (g1 <= 0.5 and y1 <= 0.3): raise ValueError('case small')
        co, G = coeffs(g, y, g0, g1, y0, y1, case, low34); tail = tail5(g, y) if case == 'small' else arb(0)
        todo = [(i/ns, (i+1)/ns, 0) for i in range(ns)]                   # ns is a power of 2: exact
        while todo:
            a, b, d = todo.pop()
            if X_below(g, y, ball(a, b)*y, co, G, tail, bound): continue
            if d >= 2: return 'g' if (g1-g0) >= (y1-y0) else 'y'
            m = (a+b)/2; todo += [(a, m, d+1), (m, b, d+1)]
        return True
    return f


def R5(g0, g1, y0, y1):
    """R_5(g) <= 1/2 for g in [1/2,1].  (R_n decreases with n, so R_n<=1/2 for all n>=5; used in case 'gbig'.)"""
    if not g0 >= 0.5: raise ValueError('R5')
    return True if Rn(ball(g0, g1), 5) < H else 'g'


def final(g0, g1, y0, y1):
    """Constants of the last step, for .1<=g<=.55, y<=.3, where X<=1/10:  eps y^2/(8 f(p_t)) with eps=(1/10)g(1-g)L^{1-g}, so
        3 log(1+eps y^2/(8 f(p_t))) <= (3/8)(1/10)(Lmax/Lmin)^{1-g}/E(p_t) g(1-g)y^2 ,   E>=ehat>=(1-y)^g .
    (ehat>=(1-y)^g is the inequality of the means; M>=0: all terms n>=1 are >=0 and FM_0>0 is checked here.)
    Certified: Lmin>=2.55, Lmax<=3.72, (1-y)^g>=.82, FM_0>0, and (3/8)(1/10)(3.72/2.55)/.82 < 7/100  (< 8/100, see slack)."""
    g = ball(g0, g1); y = ball(y0, y1); p = ball(0., 1.)*y; L = 3-(1-4*g)*y-((1-4*g)+4*g*(1-g)*y)*p
    c = arb(3)/8/10*(arb(372)/255)/(arb(82)/100)
    ok = L > arb(255)/100 and L < arb(372)/100 and (g*(1-y).log()).exp() > arb(82)/100 and c < arb(7)/100 \
        and ser(-2*g, -g, g+1, y, 20) > 0
    return True if ok else ('g' if (g1-g0) >= (y1-y0) else 'y')
