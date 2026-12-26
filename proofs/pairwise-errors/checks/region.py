"""Numerical test of the sets of the pairs (p, E_opt) for three and for four states. Not used in any proof.

Usage: python3 region.py seconds seed        (needs numpy and scipy, the time is for each line of the output)

For a slope c the program searches for large values of E_opt - c p over families with total trace one.
For three states it also prints the maximum over the quadrilateral. For four states it prints the maximum
over the points that are known from the paper. The upper bound from the inequalities is evaluated on a grid.
"""
import sys
import time
import numpy as np
from scipy.optimize import minimize
from search import H, pair_sum, least_error

r2, r3, r6 = 2 ** 0.5, 3 ** 0.5, 6 ** 0.5
KNOWN = {
    3: [(0, 0), (1 - r3 / 2, 1 / 3), (1 / 2, 1 / 2), (1, 2 / 3)],
    4: [(0, 0), ((3 - 2 * r2) / 2, 1 / 4), (1 - r3 / 2, 1 / 3), (0.12 * (10 - 21 ** 0.5 - 15 ** 0.5), 2 / 5),
        ((3 - r6) / 2, 1 / 2), ((45 - 3 * 21 ** 0.5 - 3 * 15 ** 0.5) / 35, 4 / 7), ((12 - 3 * r3) / 10, 3 / 5),
        ((3 - r2) / 2, 5 / 8), (1, 2 / 3), (3 / 2, 3 / 4)],
}


def upper(N, p):
    u = 4 * p * (1 - p / (N - 1))
    lines = {3: [((4 + 2 * r3) / 3, 0), ((1 + r3) / 6, (5 - r3) / 12), (1 / 3, 1 / 3)],
             4: [((3 + 2 * r2) / 2, 0), ((1 + r2) / 12, (7 - r2) / 12), (1 / 6, 1 / 2)]}[N]
    x = (N - 1) * (1 - 2 * p / (N - 1)) ** 2
    dual = 1 - ((x ** 0.5 + (x + 4 * N) ** 0.5) / (2 * N)) ** 2
    return np.minimum(np.minimum(u / (1 + u), dual), np.min([a * p + b for a, b in lines], axis=0))


def climb(X, c):
    shape, n, best = X.shape, X.size, [-9.0, None]

    def f(x):
        Y = (x[:n] + 1j * x[n:]).reshape(shape)
        A = Y @ H(Y)
        s = np.trace(A, axis1=1, axis2=2).real.sum()
        A = A / s
        p, G = pair_sum(A)
        out = least_error(A)
        if out is None or out[0] - out[1] > 1e-7:
            return 50.0, np.zeros_like(x)
        value = out[1] - c * p                                        # the dual value is a lower bound of E_opt
        if value > best[0]:
            best[:] = [value, (p, out[1])]
        g = (np.eye(shape[1]) - out[2]) - c * G
        D = -2 * (g - np.einsum("ixy,iyx->", g, A).real * np.eye(shape[1])) @ Y / s
        return -value, np.concatenate([D.real.ravel(), D.imag.ravel()])

    minimize(f, np.concatenate([X.real.ravel(), X.imag.ravel()]), jac=True, method="L-BFGS-B",
             options=dict(maxiter=400, ftol=1e-14, gtol=1e-9))
    return best


if __name__ == "__main__":
    seconds, seed = float(sys.argv[1]), int(sys.argv[2])
    rng, slack = np.random.default_rng(seed), 9.0
    for _ in range(3000):
        N, d = rng.integers(3, 5), rng.integers(1, 6)
        X = rng.normal(size=(N, d, d)) + 1j * rng.normal(size=(N, d, d)) * rng.integers(0, 2)
        X = X[:, :, :rng.integers(1, d + 1)] * np.exp(rng.normal(size=(N, 1, 1)) * rng.integers(0, 2))
        A = X @ H(X)
        A = A / np.trace(A, axis1=1, axis2=2).real.sum()
        out = least_error(A)
        if out is not None and out[0] - out[1] < 1e-7:
            slack = min(slack, upper(N, pair_sum(A)[0]) - out[1])
    print(f"3000 random families of three and four states, smallest value of upper bound minus E_opt: {slack:.1e}", flush=True)
    assert slack > -1e-7
    for N, slopes in ((3, (1.4, 0.8, (1 + r3) / 6, 0.4)), (4, (2.2, 1.45, 1.18, 0.8, 0.5, 0.2468, (1 + r2) / 12, 0.19))):
        grid = np.linspace(0, (N - 1) / 2, 200001)
        for c in slopes:
            rng, start, runs = np.random.default_rng([seed, N]), time.time(), []
            while time.time() - start < seconds:
                d = int(rng.integers(2, 6))
                shape = (N, d, rng.integers(1, d + 1))
                X = rng.normal(size=shape) + 1j * rng.normal(size=shape) * rng.integers(0, 2)
                runs.append(climb(X * np.exp(rng.normal(size=(N, 1, 1)) * rng.integers(0, 2)), c))
            value, (p, e) = max(runs, key=lambda r: r[0])
            known, bound = max(b - c * a for a, b in KNOWN[N]), np.max(upper(N, grid) - c * grid)
            print(f"N={N} slope {c:.4f}: {len(runs):4d} starts, largest value {value:.6f} at p={p:.5f} E={e:.5f}, "
                  f"known points {known:.6f}, upper bound on a grid {bound:.6f}", flush=True)
            assert value < bound + 1e-6 and (N == 4 or value < known + 1e-6)
