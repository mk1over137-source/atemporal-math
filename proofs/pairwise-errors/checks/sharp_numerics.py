"""Numerical tests of the proof for five or more states and of the bounds for all pairs (p, E_opt).

They are not used in any proof. The measurements are optimal up to an error of about 1e-10, which gives errors
of about 1e-5 in the first line of the output.

Usage: python3 sharp_numerics.py [number of families]
(needs numpy, and scipy because search.py imports it, about 30 seconds for 2000)
"""
import sys
import numpy as np
from search import H, least_error, pair_sum

rng = np.random.default_rng(20261226)


def simplex(N):
    """N unit vectors in R^(N-1) with inner products -1/(N-1)."""
    w, U = np.linalg.eigh(np.eye(N) - 1 / N)
    X = U[:, 1:] * np.sqrt(w[1:])
    return X / np.linalg.norm(X, axis=1, keepdims=True)


def fun(Q, g):
    w, U = np.linalg.eigh((Q + H(Q)) / 2)
    return (U * np.array([g(max(t, 0.0)) for t in w])) @ H(U)


def low(Q):
    return np.linalg.eigvalsh((Q + H(Q)) / 2)[0]


def split(Y, N):
    d = len(Y) // N
    return Y.reshape(N, d, N, d).swapaxes(1, 2)


def join(B):
    N, _, d, _ = B.shape
    return B.swapaxes(1, 2).reshape(N * d, N * d)


def diagonal(B):
    out = np.zeros((len(B), len(B)) + B[0].shape, complex)
    out[range(len(B)), range(len(B))] = B
    return join(out)


def states(N, d):
    A = []
    for _ in range(N):
        x = rng.normal(size=(d, rng.integers(1, d + 1), 2)) @ (1, 1j) * np.exp(rng.normal() * rng.integers(0, 3))
        A.append(x @ H(x))
    A = np.array(A)
    return A / np.trace(A.sum(0)).real


def from_states(A):
    """The matrices X and D of the first lemma, from a nearly optimal measurement."""
    N, d = A.shape[:2]
    M = least_error(A)[2]
    K = sum(a @ m for a, m in zip(A, M))
    K = (K + H(K)) / 2
    a = [fun(x, np.sqrt) for x in A]
    R = np.linalg.inv(K)
    X = np.array([[a[i] @ R @ a[j] if i != j else np.eye(d) for j in range(N)] for i in range(N)])
    D = [x @ m @ x for x, m in zip(a, M)]
    gram = np.array([[a[i] @ a[j] for j in range(N)] for i in range(N)])
    X, D = join(X), diagonal(D)
    error = 1 - sum(np.trace(x @ m).real for x, m in zip(A, M))
    return X, abs(X @ D @ X - join(gram)).max(), abs(np.trace(X @ D @ X - D).real - error)


def random_block(N, d):
    """A random positive block matrix with diagonal blocks 1, sometimes close to a tight frame or to 1."""
    x = rng.normal(size=(N * d, rng.integers(d, N * d + 1), 2)) @ (1, 1j)
    Y = x @ H(x)
    Y = Y + rng.choice([0, 1, 100]) * np.eye(N * d) * np.trace(Y).real / (N * d)
    r = diagonal([np.linalg.inv(np.linalg.cholesky(b)) for b in split(Y, N)[range(N), range(N)]])
    return r @ Y @ H(r)


def certificate(X, N):
    """Smallest eigenvalues of all T_i, of the two operators in the lemma without square roots, and of B_i."""
    d, nu = len(X) // N, 1 / N
    s, one = (1 - 2 * nu) ** 0.5, np.eye(d)
    C, a = (1 + s) ** 2, (1 + s) ** 2 / (4 * s)
    g, n = a - 1 + nu, N - 1
    k = fun(X, lambda x: max(1 - x, 0) ** 2)
    f = fun(X, lambda x: 1 + (2 * a - nu) * (1 - x) if x <= 1 else 1 / x - (1 - 1 / x) * (1 - nu - 1 / x) ** 2)
    delta = split(k, N)[range(N), range(N)]
    theta = np.array([(b - nu * one) @ np.linalg.inv(b + nu * one) for b in delta])
    t = diagonal(theta)
    J = f - 2 * g * (k @ t + t @ k)
    b, out = split(J, N), []
    B = [b[i, i] - one - C * sum(fun(b[i, j] @ b[j, i] / C**2, lambda q: ((1 + 4 * q) ** 0.5 - 1) / 2)
                                 for j in range(N) if j != i) for i in range(N)]
    T = split(X @ (J - diagonal(B)) @ X, N)
    V = split(X @ J @ X, N)
    for i in range(N):
        z, m = nu * (1 - nu) / s * (one + theta[i]), b[i, i] - one
        G = C * m + (z @ m + m @ z - z @ z) / n - sum(b[i, j] @ b[j, i] for j in range(N) if j != i)
        h = one + z / (n * C)
        out.append((low(one - T[i, i]), low(G), low(C * h @ (one - V[i, i]) @ h + G), low(B[i])))
    return np.min(out, axis=0)


def upper(N, p):
    r = (1 - 2 / N) ** 0.5
    C = (1 + r) ** 2
    return C * p, 1 - (1 - r) / (2 * r) * (C - (1 + C * p) / (N - 1)), 1 - 2 / N + 2 * p / (N * (N - 1))


count = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
names = ("T_i", "G_i", "C h (1 - XJX) h + G", "B_i")
worst, gram, trace, slack = np.full(4, 9.0), 0.0, 0.0, np.full(3, 9.0)
for _ in range(count):
    N, d = int(rng.integers(5, 10)), int(rng.integers(1, 5))
    A = states(N, d)
    X, e1, e2 = from_states(A)
    gram, trace = max(gram, e1), max(trace, e2)
    worst = np.minimum(worst, certificate(X, N))
    p, e = pair_sum(A)[0], least_error(A)[0]
    slack = np.minimum(slack, np.array(upper(N, p)) - e)
print(f"{count} random families of 5 to 9 states in dimensions 1 to 4")
print(f"  largest error in (XDX)_ij = a_i a_j: {gram:.1e}, in E_opt = Tr XDX - Tr D: {trace:.1e}")
print("  smallest eigenvalues: " + ", ".join(f"{k}: {v:.1e}" for k, v in zip(names, worst)))
print("  smallest difference between the three upper bounds and E_opt: " + ", ".join(f"{v:.1e}" for v in slack))
assert gram < 1e-4 and trace < 1e-5 and worst.min() > -1e-6 and slack.min() > -1e-8

worst = np.full(4, 9.0)
for _ in range(count):
    N, d = int(rng.integers(5, 13)), int(rng.integers(1, 4))
    worst = np.minimum(worst, certificate(random_block(N, d), N))
print(f"{count} random block matrices X >= 0 with X_ii = 1 for N = 5 to 12, not from states")
print("  smallest eigenvalues: " + ", ".join(f"{k}: {v:.1e}" for k, v in zip(names, worst)))
assert worst.min() > -1e-9

print("three and four states, where the proof does not apply: smallest eigenvalue of T_i for the same J")
for N in (3, 4):
    worst = min(certificate(random_block(N, int(rng.integers(1, 5))), N)[0] for _ in range(2 * count))
    print(f"  N={N}: {worst:.1e} for {2 * count} random block matrices")
    assert worst > -1e-9

print("four families on the upper boundary: p, E_opt from the dual problem, the three upper bounds")
for N in range(3, 13):
    r = (1 - 2 / N) ** 0.5
    V = simplex(N)
    points = [("simplex", np.array([np.outer(v, v) for v in V]) / N, (N - 1 - (N * (N - 2)) ** 0.5) / 2, 1 / N, (0,)),
              ("complements", np.array([np.eye(N - 1) - np.outer(v, v) for v in V]) / (N * (N - 2)), (N - 1 - 1 / r) / 2, 1 - (N - 1) / (N * (N - 2)), (1,)),
              ("N - 1 equal", np.array([1 / (N - 1)] * (N - 1) + [0.0]).reshape(N, 1, 1), (N - 2) / 2, 1 - 1 / (N - 1), (1, 2)),
              ("N equal", np.full((N, 1, 1), 1 / N), (N - 1) / 2, 1 - 1 / N, (2,))]
    for name, A, p, e, tight in points:
        q, best = pair_sum(A.astype(complex))[0], least_error(A.astype(complex))[1]
        assert abs(q - p) < 1e-9 and abs(best - e) < 1e-6 and abs(min(upper(N, p)) - e) < 1e-12
        assert all(abs(upper(N, p)[i] - e) < 1e-12 for i in tight)
        if N in (3, 5, 12):
            print(f"  N={N} {name}: {q:.9f} {best:.6f}   " + " ".join(f"{v:.9f}" for v in upper(N, p)))
print("  checked for N = 3 to 12")
