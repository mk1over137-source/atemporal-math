"""Numerical search for families with a large ratio E_sq/p. It is not used in any proof.

Usage: python3 search_square.py N d seconds seed        (needs numpy and scipy)

The same search as in search_pretty.py for the square measurement T^(-1) A_i^2 T^(-1), T = (sum A_i^2)^(1/2).
The last number is C_N.
"""
import sys
import time
import numpy as np
from search import H
from search_pretty import climb


def square(A):
    """Error of the square measurement and its derivative with respect to each A_i."""
    B = A @ A
    w, U = np.linalg.eigh(B.sum(0))
    if w[0] < 1e-13:
        return None
    t = np.sqrt(w)
    R = (U / t) @ H(U)                                                  # T^(-1)
    M, V = R @ B @ R, R @ A @ R
    C = (B @ R @ A).sum(0)
    K = -U @ ((H(U) @ (C + H(C)) @ U) / ((t[:, None] + t[None]) * np.outer(t, t))) @ H(U)
    W = V + K
    return 1 - np.einsum("ixy,iyx->", A, M).real, -(M + W @ A + A @ W)


if __name__ == "__main__":
    N, d, seconds, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    rng, start, values = np.random.default_rng([seed, N, d]), time.time(), []
    while time.time() - start < seconds:
        r = rng.integers(1, d + 1)
        X = rng.normal(size=(N, d, r)) + 1j * rng.normal(size=(N, d, r)) * rng.integers(0, 2)
        values.append(climb(X * np.exp(rng.normal(size=(N, 1, 1)) * rng.choice([0, 1, 2, 3])), square))
    print(f"N = {N}  d = {d}  starts {len(values)}  largest ratio {max(values):.8f}  "
          f"C_N = {(1 + (1 - 2 / N) ** 0.5) ** 2:.8f}", flush=True)
