"""Exact checks of the algebra in the proof of the corollary on genus and braid index.

p(v) stands for the polynomial P_K(v, 0) of a knot K.  m_k is the k-th derivative
of p(e^y) at y = 0 and H_b is the determinant of the matrix (m_{i+j}), 0 <= i, j <= b.

1. If p has at most b terms, then H_b = 0.
2. For the connected sum of b trefoils, p = (2 v^2 - v^4)^b has b + 1 terms and
   H_b is the product of the coefficients times the squared differences of the exponents.
3. m_1 = 0 and m_2 = -8 N on the sum of N trefoils, m_3 = -48 on one trefoil,
   and m_3 changes its sign when v is replaced by 1/v.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, prod
import random


def det(rows):
    a = [[Fraction(x) for x in r] for r in rows]
    n, d = len(a), Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            d = -d
        d *= a[c][c]
        for r in range(c + 1, n):
            f = a[r][c] / a[c][c]
            for k in range(c, n):
                a[r][k] -= f * a[c][k]
    return d


def moments(terms, top):
    """terms: dict exponent -> coefficient of p(v).  Returns m_0..m_top."""
    return [sum(c * e ** k for e, c in terms.items()) for k in range(top + 1)]


def hankel(terms, b):
    m = moments(terms, 2 * b)
    return det([[m[i + j] for j in range(b + 1)] for i in range(b + 1)])


def trefoils(n):
    """(2 v^2 - v^4)^n as a dict."""
    return {2 * n + 2 * i: comb(n, i) * 2 ** (n - i) * (-1) ** i for i in range(n + 1)}


random.seed(1)
for b in range(1, 8):
    for _ in range(200):
        k = random.randint(1, b)
        exps = random.sample(range(-20, 21, 2), k)
        terms = {e: random.randint(-9, 9) or 1 for e in exps}
        assert hankel(terms, b) == 0
    for n in range(b):
        assert hankel(trefoils(n), b) == 0
    t = trefoils(b)
    expected = prod(t.values()) * prod((x - y) ** 2 for x, y in combinations(t, 2))
    assert hankel(t, b) == expected != 0
    print(f"b = {b}: H_b vanishes on at most {b} terms, H_b(sum of {b} trefoils) = {expected}")

for n in range(1, 10):
    m = moments(trefoils(n), 3)
    assert m[0] == 1 and m[1] == 0 and m[2] == -8 * n
m = moments(trefoils(1), 3)
mirror = moments({-e: c for e, c in trefoils(1).items()}, 3)
assert m[3] == -48 and mirror[3] == 48
print("m_0 = 1, m_1 = 0, m_2 = -8 N on N trefoils; m_3 = -48 and +48 on the two trefoils")
