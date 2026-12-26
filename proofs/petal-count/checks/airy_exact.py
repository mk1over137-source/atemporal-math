"""The quotient kappa_n = A_n(1) / (27^n n! exp(K a_1 n^(1/3)) n^(-7/12)) and its limit kappa_A.

1. Exact integers U_n from the recurrence, A_n(1) = 2^n U_n, for n <= 1600.
2. The recursion of the walk in floating point arithmetic for n <= 6000: arrival[j,p] is the
   weight pi_T(T;j,p) of all paths from (1;0,1) that arrive at (T;j,p) by an insertion, and
   H_n(1;0,1) = sum of pi_(n+1)(s) (2/3)^v. States with eps_T v > 14 are dropped.
3. The sums M_T of pi_T q_T G_T, and the extrapolation of kappa_n and M_T to infinity.
Run: python3 -IB airy_exact.py        (about a minute; needs numpy and scipy)
"""
import math

import numpy as np
from scipy.signal import lfilter
from scipy.special import airy

A1 = -2.338107410459767
K = 3 * (3 / 16) ** (1 / 3)
EXACT, WALK = 1600, 6000


def exact_logs(nmax):
    """log(A_n(1)/(27^n n!)) for n <= nmax, from integers."""
    U, logs, norm = [1], [0.0], 1
    for n in range(1, nmax + 1):
        total, c = 0, 1                          # c = binom(2n-j, j)
        for j in range(n, 0, -1):
            total = j * (c * c * U[n - j] - total)
            c = c * (j * (2 * n - j + 1)) // ((2 * n - 2 * j + 2) * (2 * n - 2 * j + 1))
        U.append(total)
        norm *= 27 * n
        num = total << n
        k = num.bit_length() - norm.bit_length() - 80
        quotient = (num >> k) // norm if k > 0 else (num << -k) // norm
        logs.append(math.log(quotient) + k * math.log(2))
    return U, logs


def test_function(T, j, p):                      # G_T(j,p) of the paper for a = a_1
    e = (12.0 * T) ** (-1 / 3)
    x, y, z = e * (j + p), e * j, e * p
    f, df, _, _ = airy(x + A1)
    first = 1.5 * (y * y + z * z) + 5 / 6 * A1 * x
    return f + e * first * f - e * e * y * z / 2 * ((5 * A1 * x + 9 * (y * y + y * z + z * z)) * f + 18 * df)


def walk(nmax, levels):
    arrival = np.zeros((2, 2))
    arrival[0, 1] = 1.0
    h, M = [], {}
    for T in range(1, nmax + 2):
        J, P = arrival.shape
        j, p = np.arange(J)[:, None], np.arange(P)[None, :]
        h.append(float((arrival * (2 / 3) ** (j + p)).sum()))       # H_(T-1)(1;0,1)
        if T in levels:
            q = T ** (-1 / 12) * math.exp(-K * A1 * T ** (1 / 3))
            M[T] = float((arrival * q * test_function(T, j, p)).sum())
        # closings inside the stage: each lowers p by 1 with factor 2/3
        reach = lfilter([1.0], [1.0, -2 / 3], arrival[:, ::-1], axis=1)[:, ::-1]
        # the states (T;j,0) are the states (T;0,j), where the closings go on
        size = max(P, J)
        start = np.zeros(size)
        start[:P] += arrival[0]
        start[1:J] += reach[1:, 0]
        full = np.zeros((J, size))
        full[:, :P] = reach
        full[0] = lfilter([1.0], [1.0, -2 / 3], start[::-1])[::-1]
        full[:, 0] = 0.0
        cut = int(14 * (12 * (T + 1)) ** (1 / 3)) + 3
        new = np.zeros((J + 1, size + 1))
        new[1:, 1:] = full * (1 - (j + 1) / (2.0 * T)) / 3
        arrival = new[:cut, :cut]
    return h, M


def limit(points, values):                       # polynomial in n^(-1/3) through all the points
    rows = np.array([[n ** (-i / 3) for i in range(len(points))] for n in points])
    return np.linalg.solve(rows, np.array(values))[0]


if __name__ == "__main__":
    U, logs = exact_logs(EXACT)
    print("U_0, ..., U_6 =", U[:7])
    levels = (100, 200, 400, 800, 1500, 3000, 6000)
    h, M = walk(WALK, levels)

    def kappa(n):
        return 1.5 * h[n] * math.exp(-K * A1 * n ** (1 / 3)) * n ** (7 / 12)

    error = max(abs(math.expm1(math.log(1.5 * h[n]) - logs[n])) for n in range(1, EXACT + 1))
    print(f"largest relative difference between walk and exact integers, 1 <= n <= {EXACT}: {error:.1e}")
    assert error < 1e-12
    for n in (10, 100, 400, 800, 1600, 3000, 6000):
        exact = f"{math.exp(logs[n] - K * A1 * n ** (1 / 3)) * n ** (7 / 12):.5f}" if n <= EXACT else "--"
        print(f"n = {n:5d}   kappa_n = {kappa(n):.5f}   from exact integers: {exact}")
    points = (600, 900, 1320, 1980, 3000, 4200, 6000)
    print("extrapolation of kappa_n:                       kappa_A =", round(limit(points, [kappa(n) for n in points]), 5))
    c = 4.5 * 12 ** (-2 / 3) / airy(A1)[1]
    print("extrapolation of 9/2 12^(-2/3) M_T/Ai'(a_1):    kappa_A =", round(limit(levels, [c * M[T] for T in levels]), 5))
