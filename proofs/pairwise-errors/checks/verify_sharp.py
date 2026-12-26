"""Exact check of the last step for five or more states. Python standard library only.

Usage: python3 -I verify_sharp.py            (a few seconds)

All constants are rational functions of s = sqrt(1 - 2/N). The program checks, with rational numbers only,
  (1) the identities for the constants a, gamma, nu, kappa,
  (2) the scalar identities behind the two pinching inequalities,
  (3) the identity between the forms Q^0 and Q_G in the proof of the proposition on quadratic forms,
  (4) the factorization of the eight determinants, with the integer polynomials of forms.json,
  (5) that all coefficients of these polynomials in the products
      t^i (1-t)^(m-i) r^j (1-r)^(n-j),   s = 10/13 + 3t/13,   x = 1 - r  or  o = nu + (1-nu) r,
      are nonnegative and that for every j one of them is positive,
  (6) that the seventh polynomial is negative at x = 1 for three and for four states, where this proof fails.
"""
import json
from fractions import Fraction as F
from math import comb
from pathlib import Path


class P:
    """Laurent polynomials in s, x, k, f, l and B = 1/(1+s^2), a dict from exponents to coefficients."""
    n = 6

    def __init__(self, d=None):
        self.d = {m: c for m, c in (d or {}).items() if c}

    @staticmethod
    def of(q):
        return q if isinstance(q, P) else P({(0,) * P.n: F(q)})

    def __add__(self, q):
        r = dict(self.d)
        for m, c in P.of(q).d.items():
            r[m] = r.get(m, 0) + c
        return P(r)

    def __mul__(self, q):
        r = {}
        for m, c in self.d.items():
            for m2, c2 in P.of(q).d.items():
                e = tuple(i + j for i, j in zip(m, m2))
                r[e] = r.get(e, 0) + c * c2
        return P(r)

    def __pow__(self, n):
        r = P.of(1)
        for _ in range(n):
            r = r * self
        return r

    __radd__, __rmul__ = __add__, __mul__
    __neg__ = lambda self: self * -1
    __sub__ = lambda self, q: self + P.of(q) * -1
    __rsub__ = lambda self, q: P.of(q) - self

    def is_zero(self):
        """Multiply by a power of 1+s^2 to remove B."""
        top = max((m[5] for m in self.d), default=0)
        r = P()
        for m, c in self.d.items():
            r = r + P({m[:5] + (0,): c}) * (1 + s * s) ** (top - m[5])
        return not r.d


def var(i, e=1):
    return P({tuple(e if j == i else 0 for j in range(P.n)): F(1)})


s, x, k, f, l, B = (var(i) for i in range(6))
si, xi = var(0, -1), var(1, -1)
nu = (1 - s ** 2) * F(1, 2)
m1 = (1 + s ** 2) * F(1, 2)          # 1 - nu
im1 = 2 * B                          # 1/(1 - nu)
C = (1 + s) ** 2
a = C * si * F(1, 4)
a0 = a - 1
g = a - 1 + nu                       # gamma
kap = nu ** 2 * m1 * si ** 2


# quadratic forms in y, z, v, w: symmetric 4x4 matrices of P
Y, Z, V, W = ([P.of(int(i == j)) for j in range(4)] for i in range(4))


def lin(*t):
    return [sum((c * v[i] for c, v in t), P()) for i in range(4)]


def prod(p, q):
    return [[(p[i] * q[j] + p[j] * q[i]) * F(1, 2) for j in range(4)] for i in range(4)]


def comb_(*t):
    return [[sum((P.of(c) * m[i][j] for c, m in t), P()) for j in range(4)] for i in range(4)]


def zero(m):
    return all(e.is_zero() for row in m for e in row)


def form_G(x, f, k, l):
    E = 4 * a * g
    vv = 4 * a * m1 ** 2 * x + E * (1 - k) ** 2 - (1 + 2 * a - nu - f) ** 2
    vw = (nu * si * (f - 1) + 2 * g * f * k - kap + E * (nu - k) - g * (C + 2 + 2 * nu * si) * k
          - nu * m1 * (1 + s) * (x - 1))
    ww = (-4 * g ** 2 * k ** 2 - (4 * g * nu * si + E * (1 - 2 * s - nu)) * k + E * nu - kap - l * (x - 1))
    vy, wy, yy = 2 * g * (f - m1 - 2 * a * k), 2 * g * (nu - 2 * g * k), 4 * g * m1
    return comb_((vv, prod(V, V)), (2 * vw, prod(V, W)), (ww, prod(W, W)), (2 * vy, prod(V, Y)),
                 (2 * wy, prod(W, Y)), (yy, prod(Y, Y)))


def form_T(x, f, k):
    v1 = lin((a, V), (a0, W))
    big = lin((m1 * x, v1), (a * k, V))
    p, q = lin((1, big), (-a, V), (-g, W)), lin((1, Z), (-m1, W))
    return comb_((1, form_G(x, f, k, 2 * nu ** 3 * si)), (C * x * (1 - x * f), prod(v1, v1)),
                 (C * 4 * g * im1 * x * k, prod(v1, lin((1, Z), (-a, Y)))),
                 (-nu, prod(p, p)), (nu, prod(q, q)), (-nu * kap * k, prod(W, W)))


def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum(((-1) ** j * e * det([r[:j] + r[j + 1:] for r in m[1:]]) for j, e in enumerate(m[0]) if e.d), P())


def check_constants():
    ids = [nu ** 2 - 4 * s ** 2 * a * a0, kap - 4 * m1 * a * a0, g - a * nu - m1 * a0,
           2 * a * nu - g - F(1, 4) * (1 - s) * (2 + s + s ** 2), nu * si * nu - C * a0,
           4 * s * g - (1 - s) * (1 + s + 2 * s ** 2), kap - (nu * m1 * si) ** 2 * im1]
    assert all(i.is_zero() for i in ids)
    # pinching, with r = x and t = (r - nu)/(r + nu)
    r, up, dn = x, x - nu, x + nu
    # first inequality: (1-t)r = nu(1+t), and (1-t)^2 r = 4 nu^2 r/(r+nu)^2 <= nu
    assert ((dn - up) * r - nu * (dn + up)).is_zero()
    assert (nu * dn ** 2 - (dn - up) ** 2 * r - nu * (r - nu) ** 2).is_zero()
    # second inequality, multiplied by powers of r + nu
    left = up * (m1 * (a * dn + a0 * up) + a * r * dn) - m1 * up * dn          # times (r+nu)^2
    assert (left - up * (a * r * up + g * 2 * r)).is_zero()
    right = m1 * (a * dn + a0 * up) + a * r * dn - a * dn - g * up             # times (r+nu)
    assert (right - a * r * up).is_zero()
    diff = (a ** 2 * r ** 2 + kap * r) * dn ** 2 - (a * r * up + 2 * g * r) ** 2
    assert (diff - 4 * m1 * a0 * r * ((2 * a * nu - g) * r + a * nu ** 2)).is_zero()


def check_identity():
    vw = lin((1, V), (1, W))
    J = lin((f - 1, V), (-2 * g * k, W), (-2 * g, Y))                          # Jv - v
    Jv = lin((1, J), (1, V))
    Q0 = comb_((1, prod(V, V)), (1, prod(lin((C + 2, V), (2 * nu * si, vw)), J)), (-kap, prod(vw, vw)),
               (-1, prod(Jv, Jv)))
    p = lin((k, V), (-1, Y), (-nu, vw))
    E = 4 * a * g
    R = comb_((E * m1 * k, prod(V, V)), (-E, prod(p, p)),
              (E * m1 * k, prod(V, V)), (-E * m1 * k, prod(W, W)), (-E * m1 * nu, prod(vw, vw)),
              (2 * E * m1 * k, prod(V, W)), (-2 * E * m1, prod(V, Y)),
              (2 * E * (1 - s - nu) * k, prod(W, W)), (-2 * E * (1 - s - nu), prod(W, Y)),
              ((x - 1) * -4 * a * m1 ** 2, prod(V, V)), ((x - 1) * 2 * nu * m1 * (1 + s), prod(V, W)),
              ((x - 1) * l, prod(W, W)))
    assert zero(comb_((1, Q0), (-1, form_G(x, f, k, l)), (-1, R)))


def check_determinants(data):
    q = 1 + s + 2 * s ** 2
    o = x                                                                      # x stands for o = 1/x if x >= 1
    e2 = (1 + s ** 2 - 2 * o) ** 2
    low = (x, 1 + (2 * a - nu) * (1 - x), (1 - x) ** 2)
    high = (xi, o - (1 - o) * (1 - nu - o) ** 2, P())
    # determinant * denominator = numerator * polynomial
    table = {
        ("G", 0): [(16 * s ** 4, x * (1 - s) * (1 + s) ** 2 * q),
                   (128 * s ** 6, x * (1 - x) * (1 - s) ** 2 * (1 + s) ** 4 * q)],
        ("G", 1): [(64 * o * s ** 2, (1 - s) * (1 + s) ** 2 * q * e2),
                   (256 * o ** 2 * s ** 3, (1 - o) * (1 - s) ** 3 * (1 + s) ** 4 * q * e2)],
        ("T", 0): [(512 * s ** 6 * (1 + s ** 2) ** 2, x * (1 - s) ** 2 * (1 + s) ** 3 * q),
                   (16384 * s ** 8 * (1 + s ** 2) ** 2, x * (1 - x) ** 2 * (1 - s) ** 3 * (1 + s) ** 4 * q)],
        ("T", 1): [(512 * o ** 2 * s ** 3, (1 - s) ** 2 * (1 + s) ** 3 * q * e2),
                   (16384 * o ** 3 * s ** 4, (1 - o) ** 2 * (1 - s) ** 4 * (1 + s) ** 4 * q * e2)]}
    names = {("G", 0): "13", ("G", 1): "24", ("T", 0): "57", ("T", 1): "68"}
    for (form, side), rows in table.items():
        X, fx, kx = high if side else low
        m = form_G(X, fx, kx, -5 * nu ** 2 * s) if form == "G" else form_T(X, fx, kx)
        assert (m[0][0] - 4 * g * m1).is_zero() and m[0][1].is_zero()
        if form == "T":
            assert (m[1][1] - nu).is_zero()
        order = [0, 2, 3] if form == "G" else [0, 1, 2, 3]
        m = [[m[i][j] for j in order] for i in order]
        for size, (den, num), name in zip((len(m) - 1, len(m)), rows, names[form, side]):
            poly = P({(i, j, 0, 0, 0, 0): F(c) for i, j, c in data[name]})
            assert (det([r[:size] for r in m[:size]]) * den - num * poly).is_zero()
            print("determinant of", form, "size", size, "x >= 1" if side else "x <= 1", "= factors * P_" + name)


def mul1(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, c in enumerate(p):
        for j, d in enumerate(q):
            r[i + j] += c * d
    return r


def pow1(p, n):
    r = [F(1)]
    for _ in range(n):
        r = mul1(r, p)
    return r


def bernstein(p, m):
    """Coefficients of p in binom(m,i) t^i (1-t)^(m-i)."""
    p = p + [F(0)] * (m + 1 - len(p))
    assert not any(p[m + 1:])
    return [sum(p[i] * F(comb(j, i), comb(m, i)) for i in range(j + 1)) for j in range(m + 1)]


def check_signs(data):
    st = [F(10, 13), F(3, 13)]
    nut = [F(1, 2) * c for c in mul1([F(3, 13), F(-3, 13)], [F(23, 13), F(3, 13)])]     # (1-s)(1+s)/2
    omt = [1 - nut[0], -nut[1], -nut[2]]
    total = 0
    for name in "12345678":
        high = name in "2468"
        dr = max(j for _, j, _ in data[name])
        rows = [[F(0)] for _ in range(dr + 1)]                                 # coefficient of r^j, a polynomial in t
        for i, j, c in data[name]:
            for h in range(j + 1):
                w = mul1(pow1(nut, j - h), pow1(omt, h)) if high else [F((-1) ** h)]
                w = [c * comb(j, h) * v for v in mul1(w, pow1(st, i))]
                rows[h] = [(rows[h][n] if n < len(rows[h]) else 0) + (w[n] if n < len(w) else 0)
                           for n in range(max(len(rows[h]), len(w)))]
        dt = max(n for r in rows for n, v in enumerate(r) if v)
        col = [bernstein(r[:dt + 1], dt) for r in rows]
        b = [bernstein([col[j][i] for j in range(dr + 1)], dr) for i in range(dt + 1)]
        assert all(v >= 0 for r in b for v in r) and all(any(r[j] > 0 for r in b) for j in range(dr + 1))
        n = sum(len(r) for r in b)
        total += n
        print(f"P_{name}: {len(data[name])} terms, degrees ({dt},{dr}), {n} coefficients >= 0, "
              f"{sum(v == 0 for r in b for v in r)} of them zero")
    print("coefficients altogether:", total)


def check_small(data):
    for n in 4, 3:
        z = F(n, n - 2)                                                        # 1/s^2, and s^i = s^(i%2) z^(-(i//2))
        even, odd = (sum(F(c) / z ** (i // 2) for i, j, c in data["7"] if i % 2 == e) for e in (0, 1))
        assert even < 0 and (odd <= 0 or even ** 2 > odd ** 2 / z)             # even + odd * s < 0
        print(f"P_7(s,1) < 0 for N = {n}")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("forms.json").read_text())
    assert F(10, 13) ** 2 < F(3, 5)
    check_constants()
    check_identity()
    print("constants, pinching and the identity for Q_G: ok")
    check_determinants(data)
    check_signs(data)
    check_small(data)
    print("all checks passed")
