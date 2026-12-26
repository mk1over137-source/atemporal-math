"""Checks for the section `A weighted walk and explicit bounds'.

Identities are verified by computer algebra or rational arithmetic, inequalities on finite ranges
in floating point. The proofs in the paper do not use this program.
Run: python3 -IB explicit_bounds.py        (some seconds; needs sympy)
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, exp, factorial, log

import sympy as sp

R = sp.Rational
cbrt = lambda x: x ** (1 / 3)

# ---------------------------------------------------------------- identities
v, V, q, t, xi, Y, d, c, g, w = sp.symbols("v V q t xi Y d c g w")


def P(V, v):
    u = v * (V - v)
    return u + u * u / V**2


u = v * (V - v)
assert sp.simplify(P(V, v) - (v * (V - v) + v**2 * (1 - v / V) ** 2)) == 0                       # (P1)
step = R(2, 3) * P(V, v - 1) + R(1, 3) * P(V, v + 2)
assert sp.simplify(step - P(V, v) + (12 * u + 4 * (V - 2 * v) - 6) / V**2) == 0                  # (P2)
for k, rhs in ((2, -12 * u), (3, -12 * (V - 2 * v)), (4, sp.Integer(24))):
    assert sp.simplify(sp.diff(P(V, v), v, k) - rhs / V**2) == 0
assert sp.simplify(sp.diff(P(V, v) / v, v) - (-1 + (V - v) * (V - 3 * v) / V**2)) == 0           # (P4)
product = (1 + R(11, 3) / q + R(121, 18) / q**2) * (1 - 3 / (q + R(39, 10)) - R(4, 9) / q) - 1
target = (360 * t**3 + 12948 * t**2 + 42137 * t + 16486) / (162 * (2 + t) ** 3 * (10 * t + 59))
assert sp.simplify(product.subs(q, 2 + t) - target) == 0
print("lower bound: (P1), (P2), (P4) and the rational function in t are correct")

theta, uu = (1 - 2 * xi) * (1 + xi), 1 / (1 + xi)
assert sp.simplify(1 + R(2, 9) * theta * (R(3, 2) * uu) ** 2 - R(3, 2) * uu) == 0                # root of C = 1 + z C^2
assert sp.simplify(theta / uu - (1 - 3 * xi**2 - 2 * xi**3)) == 0
y = Y - d
Q = Y**2 + Y * y + y**2
assert sp.expand(Y**3 - y**3 - d * Q) == 0
assert sp.expand(Q * (8 * Y + 3) - 24 * Y**3
                 - (9 * Y**2 - 9 * d * Y - 24 * d * Y**2 + 8 * d**2 * Y + 3 * d**2)) == 0
left = (1 - c * g) * (7 * (1 + w) - 6 * v) - (7 - 6 * v) * (1 + w)
assert sp.expand(left - (6 * v * w + 6 * v * c * g - 7 * (1 + w) * c * g)) == 0
bracket = (6 * R(36787, 100000) * (2 - R(3, 5) * t) * (R(131, 75) - t / 4)
           - 7 * (1 + R(9, 25) * t) * (R(2, 3) - t / 4))
rest = sp.Poly(bracket - (R(961, 1000) * t**2 - R(3347, 1000) * t + R(3043, 1000)), t)
assert all(c > 0 for c in rest.all_coeffs())
assert R(3347, 1000) ** 2 < 4 * R(961, 1000) * R(3043, 1000)
low = min(float(bracket.subs(t, R(i, 300))) for i in range(801))
print("upper bound: the identities are correct; minimum of the bracket on [0, 8/3]: %.4f" % low)

# ---------------------------------------------------------------- the walk in rational arithmetic
U = [1]
for n in range(1, 61):
    U.append(sum((-1) ** (j + 1) * comb(2 * n - j, j) ** 2 * factorial(j) * U[n - j] for j in range(1, n + 1)))


def H(n):
    @lru_cache(None)
    def h(T, j, p):
        if p == 0:
            j, p = 0, j
        if T == n + 1:
            return Fraction(2, 3) ** (j + p)
        if p == 0:
            return Fraction(0)
        return (Fraction(2, 3) * h(T, j, p - 1)
                + Fraction(1, 3) * (1 - Fraction(j + 1, 2 * T)) * h(T + 1, j + 1, p + 1))
    return h(1, 0, 1)


for n in range(1, 16):
    assert 2**n * U[n] == Fraction(3, 2) * 27**n * factorial(n) * H(n)
print("A_n(1) = (3/2) 27^n n! H_n(1;0,1) holds exactly for 1 <= n <= 15")

# ---------------------------------------------------------------- the lower solution
def psi(T, v):
    y = cbrt(3 * T - v)
    return P(6 * y, v) if v <= 6 * y else 0.0          # without the factor exp(11 y)


worst = 9.0
for T in list(range(1, 3001)) + [10**4, 10**5, 10**6]:
    for v0 in range(1, 2 * T):
        y = cbrt(3 * T - v0)
        if v0 > 6 * y:
            break
        z = cbrt(3 * T - v0 + 1)
        j = min(v0 - 1, T - 1)                          # the largest possible j has the smallest weight
        value = 2 / 3 * psi(T, v0 - 1) + (1 - (j + 1) / (2 * T)) / 3 * psi(T + 1, v0 + 2)
        if psi(T, v0) > 0:
            worst = min(worst, exp(11 * (z - y)) * value / psi(T, v0))
assert worst > 1
print("T psi >= psi at all states with T <= 3000 and T = 10^4, 10^5, 10^6; smallest quotient %.6f" % worst)
last = min(13.85 - 13.46 * cbrt(3 * n + 2) - 2 * log(cbrt(3 * n + 2)) - log(45 / 4) + 20 * cbrt(n)
           for n in range(1, 10**5))
print("last display of the lower bound: smallest value %.3f for n < 10^5" % last)
assert last > 5.7

# ---------------------------------------------------------------- one stage of the upper bound
def par(m):
    y = cbrt(m + 27)
    x = 3 / (5 * y)
    return y, 1 / (1 + x), (1 - 2 * x) * (1 + x)


worst = 9.0
for m in list(range(0, 200)) + [10**3, 10**4, 10**6]:
    y, _, th = par(m)
    for k in list(range(1, 1500)) + [10**4, 10**5]:
        Y0, u0, _ = par(m + k)
        s = 2 * (Y0 - y) - k * (k + 1) / (4 * (m + k))
        worst = min(worst, (7 - 6 * th**k) - exp(s) * (7 - 6 * u0**k))
assert worst > 0
print("one-stage inequality on the tested m, k: smallest difference %.3e" % worst)


def stage_sum(n):                                       # Sigma(m,p) of the proof, against its bound
    @lru_cache(None)
    def r(m, p):
        if m == n:
            return 1
        return sum(p * comb(p + 2 * k, k) // (p + 2 * k) * 2**k * factorial(2 * m + k) // factorial(2 * m)
                   * r(m + k, k) for k in range(1, n - m + 1))
    return r


for n in range(1, 26):
    r = stage_sum(n)
    assert r(0, 1) == 2**n * U[n]
    for m in range(n + 1):
        for p in range(1, max(m, 1) + 1):
            y, u0, _ = par(m)
            bound = 27.0 ** (n - m) * (factorial(n) // factorial(m)) * 1.5**p * (7 - 6 * u0**p) * exp(2 * (y - par(n)[0]))
            assert r(m, p) <= bound * (1 + 1e-12)
print("the potential bounds Sigma(m,p) for all n <= 25, and Sigma(0,1) = 2^n U_n")
for n in range(1, 61):
    a = log(2**n * U[n]) - n * log(27) - log(factorial(n))
    assert -20 * cbrt(n) <= a <= log(3) + 6 - 2 * cbrt(n + 27) <= log(3) + 6 - 2 * cbrt(n)
print("the explicit bounds hold for 1 <= n <= 60")
