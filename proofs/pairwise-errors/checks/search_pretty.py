"""Numerical search for families with a large ratio E_pg/p. It is not used in any proof.

Usage: python3 search_pretty.py N d seconds seed        (needs numpy and scipy)

Each start is a random family A_i = X_i X_i^* of N matrices in dimension d. The ratio of the error of the
pretty good measurement and the pair sum p is maximized with L-BFGS. The largest values are approached for
p -> 0, so the search is stopped at p = 10^-5. The last number is the conjectured supremum L_N.
"""
import sys
import time
import numpy as np
from scipy.optimize import minimize
from search import H, pair_sum


def pretty_good(A):
    """Error of the pretty good measurement and its derivative with respect to each A_i."""
    w, U = np.linalg.eigh(A.sum(0))
    if w[0] < 1e-9:
        return None
    s = np.sqrt(w)
    T = (U / s) @ H(U)                                                  # S^(-1/2)
    M = T @ A @ T
    C = 2 * (A @ T @ A).sum(0)
    K = U @ ((H(U) @ C @ U) / ((s[:, None] + s[None]) * np.outer(s, s))) @ H(U)
    return 1 - np.einsum("ixy,iyx->", A, M).real, K - 2 * M


def climb(X, error=pretty_good):
    shape, n = X.shape, X.size

    def f(x):
        Y = (x[:n] + 1j * x[n:]).reshape(shape)
        A = Y @ H(Y)
        s = np.trace(A, axis1=1, axis2=2).real.sum()
        A = A / s
        p, G = pair_sum(A)
        out = error(A)
        if out is None or p < 1e-5 or out[0] <= 0:
            return 50.0, np.zeros_like(x)
        D = G / p - out[1] / out[0]
        D = 2 * (D - np.einsum("ixy,iyx->", D, A).real * np.eye(shape[1])) @ Y / s
        return np.log(p / out[0]), np.concatenate([D.real.ravel(), D.imag.ravel()])

    return np.exp(-minimize(f, np.concatenate([X.real.ravel(), X.imag.ravel()]), jac=True, method="L-BFGS-B",
                            options=dict(maxiter=3000, ftol=1e-15, gtol=1e-11)).fun)


if __name__ == "__main__":
    N, d, seconds, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    rng, start, values, m = np.random.default_rng([seed, N, d]), time.time(), [], N - 1
    while time.time() - start < seconds:
        r = rng.integers(1, d + 1)
        X = rng.normal(size=(N, d, r)) + 1j * rng.normal(size=(N, d, r)) * rng.integers(0, 2)
        values.append(climb(X * np.exp(rng.normal(size=(N, 1, 1)) * rng.choice([0, 1, 2, 3]))))
    print(f"N = {N}  d = {d}  starts {len(values)}  largest ratio {max(values):.5f}  "
          f"L_N = {((m - 1) * (m * m + 6 * m + 1) ** 0.5 - m * m + 6 * m - 1) / (2 * m):.5f}", flush=True)
