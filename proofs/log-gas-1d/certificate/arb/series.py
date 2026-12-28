"""Enclosures of the special functions of part (A), as jets in (g,y), with proved tail bounds.

   J (code: J)   = F(-2g,-2g;1;y)
   ehat          = (1/2)[ (sqrt(1-p)-sqrt(y-p))^{2g} + (sqrt(1-p)+sqrt(y-p))^{2g} ]
                 = sum_n (-g)_n (g)_n / ((1/2)_n n!) p^n F(n-g,1/2-g;n+1/2;y)              (|y|<1)
   M             = sum_n (-g)_n^2 (3g+1)_n / ((1/2)_n (g+1)_n n!) p^n F(-2g,n-g;n+g+1;y)
   E = ehat+M,   p = p_t = y/(2(1+gy)),   v = (1-y)^{2g}
   G(g,y) = 2 log((v+3J)/4) - 3 log(E/2) - g log((1+gy)^2/((1-p)(1+2gy)))
F = 2F1 is the Gauss series.  |.| of a jet is the weighted l1 norm of jet.py; for a jet a with constant term a0 and
"rest" of norm h (h1 for the variable g) and an integer m with m+a0>=0 we use
   |m+a| <= m+a0+h,     |1/(m+c)| <= 1/(m+c0-h)  if m+c0-h>0.                                                 (N)
"""
from jet import *


def ub(x): return arb(x).upper()

def max_arb(a, b):
    a = arb(a).upper(); b = arb(b).upper()
    need(a.is_finite() and b.is_finite(), 'max of non-finite numbers')
    return a if a >= b else b

def rest(a):
    """norm of a jet without its constant term"""
    return Jet(a.A, [a.A.zero]+a.c[1:]).norm()

def ynorm(y):
    """Norm of the jet y.  If the jets do not move y (weight h2=0) then y is a constant in [y0,y1] with y1<=1 and
    only true values y<=1 matter: the ball [y0,1] can stick out over 1 by rounding, and this excess is cut."""
    n = y.norm()
    if y.A.h2 == 0 and not (n <= 1) and n <= arb(1)+arb(2)**-20: return arb(1)
    return n


def gauss_tail(tK, K, na, nb, nc, ny):
    """TAIL LEMMA for F(a,b;c;y).  Let t_m be the m-th term, |t_K|<=tK, and suppose that for all m>=K
         |t_{m+1}|/|t_m| <= rho_m := (m+na)(m+nb)/((m+nc)(m+1)) ny ,   K+na>0, K+nb>0, K+nc>0.
    Returns an upper bound of sum_{m>K} |t_m|.  Two bounds, the smaller one is used:
     (geometric)  rho_m <= r := max(1,(K+na)/(K+nc)) max(1,(K+nb)/(K+1)) ny ;  if r<1 the sum is <= tK r/(1-r).
     (Gauss)      if ny<=1, bs<=1 and bs<=nc, where {bs,al}={na,nb}:  (m+bs)(m+1+nc-bs) <= (m+nc)(m+1), because the
                  difference is (nc-bs)(1-bs)>=0.  So rho_m <= (m+al)/(m+al+sp), sp=1+nc-al-bs, and if sp>1 Gauss' theorem
                  gives  sum_{j>=1} prod_{i<j} (K+i+al)/(K+i+al+sp) = (K+al)/(sp-1)."""
    need(K+na > 0 and K+nb > 0 and K+nc > 0, 'signs')
    best = None
    if ny < 1:
        r = ub(max_arb(arb(1), (K+na)/(K+nc))*max_arb(arb(1), (K+nb)/(arb(K)+1))*ny)
        if r < 1: best = ub(tK*r/(1-r))
    if ny <= 1:
        bs, al = (na, nb) if na <= nb else (nb, na)
        sp = arb((1+nc-al-bs).lower())
        if bs <= 1 and bs <= nc and sp > 1:
            tl = ub(tK*(K+al)/(sp-1))
            if best is None or tl < best: best = tl
    need(best is not None, 'no tail bound')
    return best


def hyper(a, b, c, y, K):
    """F(a,b;c;y) for jets a,b,c,y: terms m=0..K are summed, the rest is bounded by gauss_tail.
    By (N) the hypothesis of the lemma holds with na=a0+h_a, nb=b0+h_b, nc=c0-h_c, ny=|y|."""
    A = a.A; t = A.const(1); s = A.const(1)
    for m in range(K):
        t = t*(a+m)*(b+m)/((c+m)*(m+1))*y; s = s+t
    need(K+a.c[0] > 0 and K+b.c[0] > 0, 'signs')              # so that |m+a0|=m+a0 for m>=K
    na = ub(a.c[0])+rest(a); nb = ub(b.c[0])+rest(b); nc = arb(c.c[0].lower())-rest(c)
    return s.widen(gauss_tail(t.norm(), K, na, nb, nc, ynorm(y)))


def Mfun(g, y, p, K, Nn):
    """M: terms n<Nn are summed (each F by 'hyper'), the rest n>=Nn is bounded as follows.
    Let h = norm of g without constant term, g0 the constant term, g0l<=g0<=g0u.  Conditions: h<=1/4, Nn>=4, |y|<=1.

    (i) Bound of F_n:=F(-2g,n-g;n+g+1;y) for n>=4.  Let T_m be its terms, T_0=1.
        |T_1| <= 2|g| |n-g|/|n+1+g| <= 2|g|.
        Ratio T_{k+1}/T_k, k>=1:  |k-2g||k+n-g| / (|k+n+1+g|(k+1)).
        For k>=2g0 we have |k-2g|<=k-2g0+2h, and the Gauss comparison of gauss_tail applies with
        bs=-2g0+2h, al=n-g0+h, nc=n+1+g0-h, sp-1=1+4g0-4h =: s1.
        CASE g0<=1/2: k>=2g0 holds for all k>=1, so  sum_{m>=1}|T_m| <= |T_1| (1+(1+al)/s1) = |T_1| (n+2+3g0-3h)/s1.
        CASE g0>1/2:  for k=1 the factor is |1-2g|<=2g0-1+2h<=1+2h, NOT 1-2g0+2h.  So |T_2|<=(1/2+h)|T_1|, and the comparison
        is used from k=2 on:  sum_{m>=1}|T_m| <= |T_1| (1+(1/2+h)(1+(2+al)/s1)) = |T_1| (s1+(1/2+h)(n+3+3g0-3h))/s1.
        This is <= |T_1| (n+3+4g0)/s1, i.e. 1-4h+(1/2+h)(n+3+3g0-3h) <= n+3: the left side increases with g0 and
        with h (derivative n-5/2+3g0-6h>0 for n>=4), and at g0=1, h=1/4 it is (3/4)(n+21/4) <= n+3 for n>=4.
        In both cases  |F_n| <= FF(n) := 1+2|g|(n+3+4g0u)/(1+4g0l-4h).
    (ii) Ratio of the outer terms, n>=Nn: (n-g0+h)^2/((n+1/2)(n+1))<=1 since h<=1/4, times
        (n+1+3g0+3h)/(n+1+g0-h) (decreasing in n), times |p|;  and FF(n+1)/FF(n) <= 1+1/n <= 1+2/Nn.
    So the rest is <= |t_Nn| FF(Nn)/(1-rr) with rr the product of these factors at n=Nn."""
    A = g.A; s = A.const(0); t = A.const(1); half = arb(1)/2
    for n in range(Nn):
        s = s+t*hyper(-2*g, n-g, n+g+1, y, K)
        t = t*(n-g)*(n-g)*(3*g+(1+n))/((g+(1+n))*((n+half)*(n+1)))*p
    h = rest(g); g0u = ub(g.c[0]); g0l = arb(g.c[0].lower())
    need(Nn >= 4 and h <= arb(1)/4 and ynorm(y) <= 1, 'conditions of the tail of M')
    s1 = 1+4*g0l-4*h; need(s1 > 0, 's1')
    n = arb(Nn)
    rr = ub((n+1+3*g0u+3*h)/(n+1+g0l-h)*p.norm()*(1+arb(2)/Nn)); need(rr < 1, 'ratio in M')
    FF = 1+2*ub(g.norm())*(Nn+3+4*g0u)/s1
    return s.widen(ub(t.norm()*FF/(1-rr)))


def ehat_series(g, y, p, K, Nn):
    """ehat by its double series; needs |y|<1.  Rest n>=Nn>=1, h=norm of g without constant term, h<=1/8:
        F(1/2-g,n-g;n+1/2;y): |m+1/2-g|<=m+1 and |m+n-g|<=m+n+1/2, so |F|<=1/(1-|y|).
        Outer ratio: |n-g||n+g| <= (n-g0+h)(n+g0+h) <= (n+h)^2 <= (n+1/2)(n+1), so it is <= |p|.
        Rest <= |t_Nn|/((1-|y|)(1-|p|))."""
    A = g.A; s = A.const(0); t = A.const(1); half = arb(1)/2
    for n in range(Nn):
        s = s+t*hyper(half-g, n-g, A.const(n+half), y, K)
        t = t*(n-g)*(n+g)/((n+half)*(n+1))*p
    ny = y.norm(); np = p.norm(); h = rest(g)
    need(Nn >= 1 and ny < 1 and np < 1 and h <= arb(1)/8, 'conditions of the tail of ehat')
    return s.widen(ub(t.norm()/((1-ny)*(1-np))))


def pt(g, y): return y/(2*(1+g*y))

def ehat_closed(g, y, p):
    """ehat from the closed form.  rho=sqrt(1-p)+sqrt(y-p), and the other root is (1-y)/rho.  Needs 0<y<1."""
    l2 = ((1-p).sqrt()+(y-p).sqrt()).log(); l1 = (1-y).log()-l2
    return ((2*g*l2).exp()+(2*g*l1).exp())*(arb(1)/2)

def Zfun(g, y, p):
    """log((1+gy)^2/((1-p)(1+2gy)))"""
    return 2*(1+g*y).log()-(1-p).log()-(1+2*g*y).log()

def Gfun(g, y, K, Nn, mode):
    """G(g,y) as a jet.  mode 'ser': ehat by the series (regular at y=0); mode 'cl': closed form (y away from 0)."""
    p = pt(g, y)
    M = Mfun(g, y, p, K, Nn)
    e = ehat_series(g, y, p, K, Nn) if mode == 'ser' else ehat_closed(g, y, p)
    J = hyper(-2*g, -2*g, g.A.const(1), y, K)
    v = (2*g*(1-y).log()).exp()
    return 2*((v+3*J)*(arb(1)/4)).log()-3*((e+M)*(arb(1)/2)).log()-g*Zfun(g, y, p)
