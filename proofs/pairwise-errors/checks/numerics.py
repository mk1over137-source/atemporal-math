"""Numerical tests of the statements in the paper. They are not used in any proof.

Usage: python3 numerics.py [number of random families]        (needs numpy, about 20 seconds for 60000)
"""
import sys
import numpy as np

rng = np.random.default_rng(20261226)
H = lambda Z: Z.conj().swapaxes(-1, -2)
tr = lambda Z: np.trace(Z).real


def power(S, x):
    """S^x on the support of S."""
    w, U = np.linalg.eigh(S)
    keep = w > 1e-12 * max(w.max(), 1e-300)
    return (U[:, keep] * w[keep] ** x) @ H(U[:, keep])


def pair(A, B):
    return (tr(A + B) - np.abs(np.linalg.eigvalsh(A - B)).sum()) / 2


def pair_sum(A):
    return sum(pair(A[i], A[j]) for i in range(len(A)) for j in range(i + 1, len(A)))


def error(A, M):
    return sum(tr(a) for a in A) - sum(tr(a @ m) for a, m in zip(A, M))


def pretty_good(A):
    s = power(sum(A), -0.5)
    return error(A, [s @ a @ s for a in A])


def square(A):
    """Error of the square measurement and Tr T, from the singular values of the column of all A_i."""
    U, w, V = np.linalg.svd(np.concatenate(A), full_matrices=False)
    Z = (U @ V).reshape(len(A), *A[0].shape)                       # Z_i = A_i T^(-1)
    return error(A, [H(z) @ z for z in Z]), w.sum()


def bound(p, N):
    u = 4 * p * (1 - p / (N - 1))
    return u / (1 + u)


def quadratic(p, N):
    return 1 - 1 / N - 2 * (N - 1) / N**2 * (1 - 2 * p / (N - 1)) ** 2


def dual(p, N):
    n, x = N - 1, (1 - 2 * p / (N - 1)) ** 2
    return 1 - (((n * x) ** 0.5 + (n * x + 4 * N) ** 0.5) / (2 * N)) ** 2


def family():
    N, d = rng.integers(2, 7), rng.integers(1, 7)
    X = rng.normal(size=(N, d, d)) + 1j * rng.normal(size=(N, d, d)) * rng.integers(0, 2)
    A = []
    for x in X:
        x = x[:, : rng.integers(1, d + 1)] * np.exp(rng.normal() * rng.integers(0, 3))
        if rng.random() < 0.3:                                       # close to a common vector
            x = x * 0.1 + np.eye(d)[:, :1]
        A.append(x @ H(x))
    s = sum(tr(a) for a in A)
    return [a / s for a in A]


def rank_one(vectors):
    A = [np.outer(v, np.conj(v)) for v in np.asarray(vectors, dtype=complex)]
    s = sum(tr(a) for a in A)
    return [a / s for a in A]


def simplex(N):
    """N unit vectors in R^(N-1) with inner products -1/(N-1)."""
    V = np.eye(N) - 1 / N
    w, U = np.linalg.eigh(V)
    X = U[:, 1:] * np.sqrt(w[1:])
    return X / np.linalg.norm(X, axis=1, keepdims=True)


count = int(sys.argv[1]) if len(sys.argv) > 1 else 60000
slack = {"1 - (Tr T)^2 <= u/(1+u)": 9.0, "square measurement <= 1 - (Tr T)^2": 9.0, "pretty good measurement <= u/(1+u)": 9.0,
         "1 - (Tr T)^2 <= quadratic bound": 9.0, "pretty good measurement <= quadratic bound": 9.0}
for _ in range(count):
    A = family()
    p = pair_sum(A)
    b, c, g = bound(p, len(A)), quadratic(p, len(A)), pretty_good(A)
    q, t = square(A)
    for k, v in zip(slack, (b - 1 + t * t, 1 - t * t - q, b - g, c - 1 + t * t, c - g)):
        slack[k] = min(slack[k], v)
print(f"{count} random families with 2 to 6 states in dimensions 1 to 6, smallest right side minus left side")
for k, v in slack.items():
    print(f"  {k}: {v:.1e}")
    assert v > -1e-8

print("equality for the regular simplex and for the states of the second example, error of the two measurements and bound")
s0, sx, sy, sz = np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
gamma = [np.kron(sx, s0), np.kron(sy, s0), np.kron(sz, sx), np.kron(sz, sy)]
assert all(np.allclose(a @ b + b @ a, 2 * (i == j) * np.eye(4)) for i, a in enumerate(gamma) for j, b in enumerate(gamma))
second = [(np.eye(4) + sum(x * g for x, g in zip(v, gamma))) / 20 for v in simplex(5)]
for name, A in [(f"simplex N={N}", rank_one(simplex(N))) for N in range(3, 8)] + [("rank two N=5 d=4", second)]:
    p, N = pair_sum(A), len(A)
    print(f"  {name}: {square(A)[0]:.12f} {pretty_good(A):.12f} {bound(p, N):.12f}   error/p = {pretty_good(A) / p:.9f}   C_N = {(1 + (1 - 2 / N) ** 0.5) ** 2:.9f}")
    assert abs(square(A)[0] - bound(p, N)) < 1e-10 and abs(pretty_good(A) - bound(p, N)) < 1e-10

print("the smallest of the three bounds for E_opt changes at (N - 1 - sqrt(N(N-1)/2))/2 and at (N - 2)/2")
for N in range(3, 9):
    n = N - 1
    grid = np.linspace(1e-6, n / 2 - 1e-6, 200001)
    which = np.argmin([bound(grid, N), dual(grid, N), 1 - 2 / N + 2 * grid / (N * n)], axis=0)
    a, b = (n - (N * n / 2) ** 0.5) / 2, (N - 2) / 2
    print(f"  N={N}: {a:.4f} {b:.4f}")
    assert np.all(which[grid < a - 1e-5] == 0) and np.all(which[(grid > a + 1e-5) & (grid < b - 1e-5)] == 1) and np.all(which[grid > b + 1e-5] == 2)
    assert np.all(quadratic(grid, N) > np.minimum(bound(grid, N), dual(grid, N)) - 1e-12)

print("the complements (1 - P_i)/(N(N-2)) for the regular simplex: p, error of a measurement, 1 - Tr H, bound in terms of the complements")
for N in range(3, 9):
    Q = [np.eye(N - 1) - np.outer(v, v) for v in simplex(N)]
    A, M = [q / (N * (N - 2)) for q in Q], [q * (N - 1) / (N * (N - 2)) for q in Q]
    p, e = pair_sum(A), 1 - (N - 1) / (N * (N - 2))
    print(f"  N={N}: {p:.9f} {error(A, M):.9f} {e:.9f} {dual(p, N):.9f}")
    assert np.allclose(sum(M), np.eye(N - 1)) and abs(error(A, M) - e) < 1e-12 and abs(dual(p, N) - e) < 1e-12

print("small errors: the N vectors (1,0), x(1, sqrt((m-1)b) x_j), m = N-1, with the best b, error/p for the pretty good measurement")
for N in range(3, 8):
    m = N - 1
    root = (m * m + 6 * m + 1) ** 0.5
    w = (3 * m + 1 - root) / (2 * m)
    b = 2 * m / (w * w - 2 * m * w + 2 * m)
    L = ((m - 1) * root - m * m + 6 * m - 1) / (2 * m)
    values = []
    for x in (1e-2, 1e-3, 1e-4):
        A = rank_one([[1] + [0] * (m - 1)] + [[x, *(x * ((m - 1) * b) ** 0.5 * v)] for v in simplex(m)])
        values.append(pretty_good(A) / pair_sum(A))
    print(f"  N={N}: x = 0.01, 0.001, 0.0001: " + ", ".join(f"{v:.5f}" for v in values)
          + f"   L_N = {L:.5f}   4-4/N = {4 - 4 / N:.5f}   C_N = {(1 + (1 - 2 / N) ** 0.5) ** 2:.5f}")
    assert abs(values[-1] - L) < 1e-2

print("one state against the others, four vectors in dimension three: sum of the errors and 4p")
A = [np.outer(v, v) for v in np.array([(2, 1, 0), (0, 1, 2), (1, -1, 0), (0, -1, 1)], dtype=float)]
total = sum(pair(a, sum(A) - a) for a in A)
print(f"  {total:.9f} {4 * pair_sum(A):.9f}")
assert abs(total - (19 - 2 * 7 ** 0.5 - 97 ** 0.5)) < 1e-9 and abs(pair_sum(A) - (21 - 6 * 5 ** 0.5 - 2 * 6 ** 0.5 - 3 ** 0.5)) < 1e-9

print("known points for three and four states: p, error of a measurement, 1 - Tr H with H >= A_i, upper bounds")
r2, r3 = 2 ** 0.5, 3 ** 0.5
LINES = {3: [((4 + 2 * r3) / 3, 0), ((1 + r3) / 6, (5 - r3) / 12), (1 / 3, 1 / 3)],
         4: [((3 + 2 * r2) / 2, 0), ((1 + r2) / 12, (7 - r2) / 12), (1 / 6, 1 / 2)]}
P = [np.outer(v, v) for v in simplex(4)]
turn = [2 * np.pi * k / 3 for k in range(3)]
v = [np.outer(x, x) for x in ([0.4 ** 0.5 * np.cos(t), 0.4 ** 0.5 * np.sin(t), 0.6 ** 0.5] for t in turn)]
plane = np.diag([1.0, 1.0, 0.0])
one = np.eye(1)
POINTS = [("trine", [x / 3 for x in map(lambda y: np.outer(y, y), simplex(3))], None, np.eye(2) / 3, 1 / 3),
          ("two equal states", [one / 2, one / 2, 0 * one], [one, 0 * one, 0 * one], one / 2, 1 / 2),
          ("three equal states", [one / 3] * 3, [one / 3] * 3, one / 3, 2 / 3),
          ("complements of the tetrahedron", [(np.eye(3) - x) / 8 for x in P], [(np.eye(3) - x * 1.0) * 3 / 8 for x in P], np.eye(3) / 8, 5 / 8),
          ("a plane and three vectors", [plane / 5] + [x / 5 for x in v], [plane * 2 / 3] + [x * 5 / 9 for x in v], np.eye(3) / 5, 2 / 5),
          ("complements of these matrices", [(np.eye(3) - x) / 7 for x in [plane] + v],
           [(np.eye(3) - plane) / 2] + [(np.eye(3) - x) / 2.4 for x in v], np.eye(3) / 7, 4 / 7),
          ("complements of the trine and zero", [np.eye(2) / 5] + [np.eye(2) / 5 - np.outer(x, x) / 5 for x in simplex(3)],
           [np.eye(2)] + [0 * np.eye(2)] * 3, np.eye(2) / 5, 3 / 5)]
# weights 0.195 and 0.61/3 instead of 1/5: the best measurement has the vectors (q cos, q sin, 3^(-1/2)) and 1 - 3q^2/2
c, b = 0.195, 0.61 / 3
q = 3 * b * 0.08 ** 0.5 / (3 * c - 1.2 * b)
m = [np.outer(x, x) for x in ([q * np.cos(t), q * np.sin(t), 3 ** -0.5] for t in turn)]
top = 0.6 / (1 / b - 0.4 / c)
POINTS.append(("the plane with weight 0.195", [c * plane] + [b * x for x in v], [(1 - 1.5 * q * q) * plane] + m,
               np.diag([c, c, top]), 1 - 2 * c - top))
for name, A, M, h, e in POINTS:
    M = M or [s @ a @ s for s in [power(sum(A), -0.5)] for a in A]
    p = pair_sum(A)
    assert np.allclose(sum(M), np.eye(len(h))) and min(np.linalg.eigvalsh(h - a)[0] for a in A) > -1e-12
    print(f"  {name}: {p:.9f} {error(A, M):.9f} {1 - tr(h):.9f}   " + " ".join(f"{a * p + b:.6f}" for a, b in LINES[len(A)]))
    assert abs(error(A, M) - e) < 1e-12 and abs(1 - tr(h) - e) < 1e-12 and all(a * p + b > e - 1e-12 for a, b in LINES[len(A)])
p, e = pair_sum(POINTS[-1][1]), POINTS[-1][4]
polygon = np.interp(p, [1 - r3 / 2, pair_sum(POINTS[4][1]), (3 - 6 ** 0.5) / 2], [1 / 3, 2 / 5, 1 / 2])
print(f"  the last point is above the polygon through the others: {e:.6f} > {polygon:.6f}")
assert e > polygon + 4e-4

print("frames from random subsets of Z/N with N/d = 2, p close to 1/4: pair sum, error and 4p/(1+4p)")
for d in (50, 200, 800):
    N = 2 * d
    c = np.abs(np.fft.fft(np.isin(np.arange(N), rng.choice(N, d, replace=False)))[1:] / d) ** 2
    p = (1 - np.sqrt(1 - c)).sum() / 2
    print(f"  d = {d}: {p:.6f} {1 - d / N:.6f} {4 * p / (1 + 4 * p):.6f}")
