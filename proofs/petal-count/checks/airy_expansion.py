"""The expansion behind the test function G_T (Lemma on the test function), by computer algebra.

Notation of the paper: e = eps_T = (12T)^(-1/3), x = e v, y = e j, f'' = (x+a) f with a symbolic zero a.
An expression A f + B f' with polynomials A, B in x, y, a is stored as the pair (A, B).
The program starts from q_T = T^(-rho) exp(-K a T^(1/3)) and G = f + e g1 + e^2 g2 with unknown
rho, g1, g2, derives them order by order and compares the result with the formulas of the paper.
Then it verifies that the orders e^0, ..., e^3 of
  2/3 G(e, x-e, y) + 1/3 (1 - 6 e^2 (y+e)) mu(e) G(lam e, lam (x+2e), lam (y+e)) - G(e, x, y)
vanish identically.
Run: python3 -IB airy_expansion.py        (some seconds; needs sympy)
"""
import sympy as sp

x, y, a, e, rho = sp.symbols("x y a e rho")
R = sp.Rational
ORDER = 5                                       # work modulo e^5


def cut(expr):
    expr = sp.expand(expr)
    return sum(expr.coeff(e, k) * e**k for k in range(ORDER))


def series(expr, n=ORDER):
    return sp.expand(sp.series(expr, e, 0, n).removeO())


def d_dx(pair):                                 # derivative of A f + B f'
    A, B = pair
    return sp.expand(sp.diff(A, x) + (x + a) * B), sp.expand(A + sp.diff(B, x))


def shift(pair, h, k):                          # the pair at (x+h, y+k), for h, k of order e
    out, term = [0, 0], pair
    for i in range(ORDER):
        for m in (0, 1):
            out[m] = cut(out[m] + cut(h**i) * sp.sympify(term[m]).subs(y, y + k) / sp.factorial(i))
        term = d_dx(term)
    return out


# one insertion: T -> T+1, with 1/T = 12 e^3 and K T^(1/3) = 3/(4e)
assert sp.simplify(3 * R(3, 16) ** R(1, 3) - 9 / sp.Integer(12) ** R(2, 3)) == 0
lam = series((1 + 12 * e**3) ** R(-1, 3))
exponent = -R(3, 4) * a * sp.cancel(sp.expand((series((1 + 12 * e**3) ** R(1, 3), ORDER + 2) - 1)) / e)
mu = series(sp.exp(sp.expand(exponent - rho * 12 * e**3)))
print("mu =", sp.collect(mu, e))


def residual(g0, g1, g2):
    def total(s):
        return [sp.expand(sum(s**i * g[m] for i, g in enumerate((g0, g1, g2)))) for m in (0, 1)]
    here = total(e)
    closing = shift(here, -e, sp.Integer(0))
    insertion = shift(total(cut(lam * e)), cut((x + 2 * e) * lam - x), cut((y + e) * lam - y))
    weight = cut((1 - 6 * e**2 * (y + e)) * mu)
    return [cut(R(2, 3) * closing[m] + R(1, 3) * weight * insertion[m] - here[m]) for m in (0, 1)]


def mean(A):                                    # average over 0 <= y <= x
    return sp.expand(sp.integrate(A, (y, 0, x)) / x)


def solve_y(A):                                 # B with (1/3) dB/dy + A = mean(A) and B = 0 at y = 0, x
    return sp.expand(-3 * sp.integrate(A - mean(A), (y, 0, y)))


zero, one = sp.Integer(0), sp.Integer(1)
g0, none = (one, zero), (zero, zero)
r = residual(g0, none, none)
assert all(c.coeff(e, k) == 0 for c in r for k in (0, 1))
r2 = [c.coeff(e, 2) for c in r]
assert [mean(c) for c in r2] == [0, 0]          # the average at order e^2 is Airy's equation
p, s = sp.symbols("p s")                        # free part p x^2 + s x of g1
g1 = (solve_y(r2[0]) + p * x**2 + s * x, solve_y(r2[1]))
r3 = [mean(c.coeff(e, 3)) for c in residual(g0, g1, none)]
eqs = [c for part in r3 for c in sp.Poly(part, x).coeffs()]
solution, = sp.solve(eqs, [p, s, rho], dict=True)
print("averages at order e^3 give", solution)
mu = sp.expand(mu.subs(solution))
g1 = tuple(sp.expand(c.subs(solution)) for c in g1)
r3 = [c.coeff(e, 3) for c in residual(g0, g1, none)]
assert [mean(c) for c in r3] == [0, 0]
g2 = tuple(solve_y(c) for c in r3)

z = x - y
assert solution[rho] == R(1, 12)
assert sp.expand(g1[0] - (R(3, 2) * (y**2 + z**2) + R(5, 6) * a * x)) == 0 and g1[1] == 0
assert sp.expand(g2[0] + R(1, 2) * y * z * (5 * a * x + 9 * (y**2 + y * z + z**2))) == 0
assert sp.expand(g2[1] + 9 * y * z) == 0
print("rho = 1/12, Q_1 and the last term of G_T agree with the paper")

r = residual(g0, g1, g2)
assert all(sp.expand(c.coeff(e, k)) == 0 for c in r for k in range(4))
print("the orders e^0, ..., e^3 vanish identically")
print("order e^4, factor of f :", sp.factor(r[0].coeff(e, 4)))
print("order e^4, factor of f':", sp.factor(r[1].coeff(e, 4)))
