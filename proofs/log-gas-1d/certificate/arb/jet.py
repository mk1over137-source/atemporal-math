"""Truncated Taylor arithmetic in (g,y) over Arb balls, with a weighted l1 norm.

A Jet stores the coefficients c[i,j] of dg^i dy^j for (i,j) in a down-closed index set.
The base point (g,y) may be a ball (a box).  Then every coefficient is a ball that contains the
Taylor coefficient at EVERY point of the box.

Norm.  For weights h1,h2>0 put |f| = sum |c_ij| h1^i h2^j.  The truncated power series form an algebra
with |f*k| <= |f| |k|.  So an infinite sum of jets can be bounded term by term, and a remainder of norm <= b
has |c_ij| <= b/(h1^i h2^j).  This is how every series tail in series.py enters a coefficient.
The weights are free: any positive value is allowed, so rounding in h1, h2 does not matter.

Rigour.  All operations are Arb operations (outward rounding is done by Arb, precision 80 bits).
Python floats occur only as exact dyadic numbers (end points of boxes, weights).
A comparison a>b of balls is True only if it holds for all points of the two balls; NaN compares False.
"""
from flint import arb, ctx
ctx.prec = 80


class NoBound(Exception):
    """A hypothesis of a tail lemma is not satisfied on this box.  The box is then split, never accepted."""


def need(cond, msg=''):
    """Like assert, but it also works under 'python -O'."""
    if cond is not True:
        raise NoBound(msg)


class Alg:
    def __init__(s, idx, h1, h2):
        s.idx = list(idx); s.pos = {e: k for k, e in enumerate(s.idx)}; s.n = len(s.idx)
        for i, j in s.idx:                                   # down-closed, constant term first
            if (i and (i-1, j) not in s.pos) or (j and (i, j-1) not in s.pos): raise ValueError('index set')
        if s.idx[0] != (0, 0): raise ValueError('index set')
        s.deg = max(i+j for i, j in s.idx)
        s.tab = [(a, b, s.pos[(e[0]+f[0], e[1]+f[1])]) for a, e in enumerate(s.idx) for b, f in enumerate(s.idx)
                 if (e[0]+f[0], e[1]+f[1]) in s.pos]
        s.h1 = arb(h1); s.h2 = arb(h2); s.w = [s.h1**i*s.h2**j for i, j in s.idx]
        if not all(w > 0 for w in s.w): raise ValueError('weights')
        s.zero = arb(0)

    def const(s, c): return Jet(s, [arb(c)]+[s.zero]*(s.n-1))

    def var(s, g, y):
        G = s.const(g); Y = s.const(y)
        if (1, 0) in s.pos: G.c[s.pos[(1, 0)]] = arb(1)
        if (0, 1) in s.pos: Y.c[s.pos[(0, 1)]] = arb(1)
        return G, Y


class Jet:
    __slots__ = ('A', 'c')
    def __init__(s, A, c): s.A = A; s.c = c

    def __add__(s, o):
        if isinstance(o, Jet): return Jet(s.A, [a+b for a, b in zip(s.c, o.c)])
        c = list(s.c); c[0] = c[0]+o; return Jet(s.A, c)
    __radd__ = __add__
    def __neg__(s): return Jet(s.A, [-a for a in s.c])
    def __sub__(s, o): return s+(-o)
    def __rsub__(s, o): return (-s)+o

    def __mul__(s, o):
        if not isinstance(o, Jet): return Jet(s.A, [a*o for a in s.c])
        r = [s.A.zero]*s.A.n; x = s.c; y = o.c
        for a, b, k in s.A.tab: r[k] = r[k]+x[a]*y[b]
        return Jet(s.A, r)
    __rmul__ = __mul__

    def _comp(s, co):
        """sum_k co[k] N^k, N = the part without constant term; N^k=0 for k>deg, so this is exact."""
        N = Jet(s.A, [s.A.zero]+s.c[1:]); r = s.A.const(co[-1])
        for k in range(len(co)-2, -1, -1): r = r*N+co[k]
        return r

    def inv(s):
        a = 1/s.c[0]; co = [a]
        for _ in range(s.A.deg): co.append(-co[-1]*a)
        return s._comp(co)
    def __truediv__(s, o):
        if isinstance(o, Jet): return s*o.inv()
        return s*(1/arb(o))
    def __rtruediv__(s, o): return s.inv()*o

    def log(s):
        a = 1/s.c[0]; co = [s.c[0].log()]; p = arb(1)
        for k in range(1, s.A.deg+1): p = p*a; co.append(p/k*(1 if k % 2 else -1))
        return s._comp(co)
    def exp(s):
        co = [s.c[0].exp()]
        for k in range(1, s.A.deg+1): co.append(co[-1]/k)
        return s._comp(co)
    def sqrt(s):
        co = [s.c[0].sqrt()]; a = 1/s.c[0]
        for k in range(1, s.A.deg+1): co.append(co[-1]*a*(arb(3)/2-k)/k)
        return s._comp(co)

    def norm(s):
        """upper bound (an exact number) of the norm at every point of the box"""
        t = arb(0)
        for a, w in zip(s.c, s.A.w): t += a.abs_upper()*w
        return t.upper()
    def widen(s, b):
        """add an unknown remainder of norm <= b"""
        need(b.is_finite(), 'tail not finite')
        return Jet(s.A, [a+arb(0, (b/w).upper()) for a, w in zip(s.c, s.A.w)])
    def __getitem__(s, e): return s.c[s.A.pos[e]]
