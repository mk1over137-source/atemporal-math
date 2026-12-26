"""Numerical search for families with a large ratio E_opt/p. It is not used in any proof.

Usage: python3 search.py N d seconds seed        (needs numpy and scipy)

Each start is a random family A_i = X_i X_i^* of N matrices in dimension d. The ratio is maximized with
L-BFGS. The least error is computed from the dual problem, min Tr H with H >= A_i, by Newton's method
with a logarithmic barrier. The reported ratio uses the primal value of a measurement, so it is at
least the true ratio up to rounding.
"""
import sys
import time
import numpy as np
from scipy.optimize import minimize

H = lambda Z: Z.conj().swapaxes(-1, -2)


def pair_sum(A):
    """p and its derivative with respect to each A_i."""
    N, d = A.shape[:2]
    p, G = 0.0, np.zeros_like(A)
    for i in range(N):
        for j in range(i):
            w, U = np.linalg.eigh(A[i] - A[j])
            s = (U * np.sign(w)) @ H(U)
            p += (np.trace(A[i] + A[j]).real - abs(w).sum()) / 2
            G[i] += (np.eye(d) - s) / 2
            G[j] += (np.eye(d) + s) / 2
    return p, G


def least_error(A, final=1e-10):
    """Error of a nearly optimal measurement M, the dual lower bound, and M."""
    N, d = A.shape[:2]
    one, S = np.eye(d), A.sum(0)
    h, mu = S + 0.3 * one / d, 0.3 / (N * d)
    try:
        for _ in range(300):
            Z = np.linalg.inv(h - A)
            g = Z.sum(0) - one / mu
            K = np.einsum("ixp,iqy->xypq", Z, Z).reshape(d * d, d * d)
            step = np.linalg.solve(K, g.reshape(-1)).reshape(d, d)
            step = (step + H(step)) / 2
            size = np.sqrt(abs(np.einsum("xy,yx->", g, step).real))
            t = 1.0 if size < 0.3 else 1 / (1 + size)
            h = h + t * step
            if size < 0.1:
                if mu <= final and size < 1e-3:
                    break
                mu = max(mu * 0.15, final)
    except np.linalg.LinAlgError:
        return None
    Z = mu * np.linalg.inv(h - A)
    w, U = np.linalg.eigh(Z.sum(0))
    r = (U / np.sqrt(w)) @ H(U)
    M = r @ Z @ r
    return 1 - np.einsum("ixy,iyx->", A, M).real, 1 - np.trace(h).real, M


def climb(X):
    shape, n, best = X.shape, X.size, [0.0, None]

    def f(x):
        Y = (x[:n] + 1j * x[n:]).reshape(shape)
        A = Y @ H(Y)
        s = np.trace(A, axis1=1, axis2=2).real.sum()
        A = A / s
        p, G = pair_sum(A)
        out = least_error(A)
        if out is None or p < 1e-7 or out[0] - out[1] > 1e-7:
            return 50.0, np.zeros_like(x)
        e, _, M = out
        if e / p > best[0]:
            best[:] = [e / p, A]
        D = 2 * (G / p - (np.eye(shape[1]) - M) / e) @ Y / s
        return np.log(p / e), np.concatenate([D.real.ravel(), D.imag.ravel()])

    minimize(f, np.concatenate([X.real.ravel(), X.imag.ravel()]), jac=True, method="L-BFGS-B",
             options=dict(maxiter=600, ftol=1e-15, gtol=1e-10))
    return best


if __name__ == "__main__":
    N, d, seconds, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    rng, start, values = np.random.default_rng([seed, N, d]), time.time(), []
    while time.time() - start < seconds:
        r = rng.integers(1, d + 1)
        X = rng.normal(size=(N, d, r)) + 1j * rng.normal(size=(N, d, r)) * rng.integers(0, 2)
        X = X * np.exp(rng.normal(size=(N, 1, 1)) * rng.choice([0.0, 1.0]))
        values.append(climb(X)[0])
    top, count = np.unique(np.round(values, 3), return_counts=True)
    print(f"N = {N}  d = {d}  starts {len(values)}  largest ratio {max(values):.8f}  "
          f"C_N = {(1 + (1 - 2 / N) ** 0.5) ** 2:.8f}  most frequent end values "
          + ", ".join(f"{top[k]} ({count[k]})" for k in np.argsort(-count)[:3]), flush=True)
