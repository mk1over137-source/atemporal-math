"""Exact values of F_N for N <= 1001, the table of the bounds and the fits for F_N.

Section `Numerical tables and finite checks': all columns of the table of log(X/(27^n n!)).
Section `The constant, numerical evidence and the literature': the fits for F_N.
F_N comes from the exact recurrence of Theorem 1, A_n(1) = 2^n U_n from the recurrence for U_n.
Run: python3 -IB petal_values.py        (about 30 seconds; needs mpmath)
"""
from fractions import Fraction
from math import comb

from mpmath import mp, mpf, airyaizero, cbrt, exp, log, loggamma, matrix, nstr, qr_solve

mp.dps = 50
K = 3 * cbrt(mpf(3) / 16)
A1 = airyaizero(1)


def petal_counts(nmax):
    """[F_1, F_3, ..., F_(2 nmax+1)].

    Let N = 2n+1, s = 2a+1, t = s+d and M = n-a-d. Then [x^N] Phi^s Psi^d = 2^d e(M), where
    e(M) = [w^M] (1+w)^s (1-w)^(-t) satisfies (M+1) e(M+1) = (s+t) e(M) + (d+M-1) e(M-1).
    For d > 0 the factor binom(t,s) t!/(s! t^2) is binom(t-1,s-1) (t-1)!/s! divided by s,
    and s divides F_s because rotations act freely.
    """
    rest = [0] * (nmax + 1)               # sum over s < N in the recurrence, without the factor N^2
    values = []
    for a in range(nmax + 1):
        s = 2 * a + 1
        f = 2 * s - s * s * rest[a] if a else 1
        assert f == int(f) and int(f) % s == 0
        f = int(f)
        values.append(f)
        part = [0] * (nmax - a + 1)       # contributions of this s, without the factor F_s/s
        ratio = 1                         # (t-1)!/s!
        for d in range(1, nmax - a + 1):
            t = s + d
            if d > 1:
                ratio *= t - 1
            c = (comb(t - 1, s - 1) * ratio << d) * (-1) ** d
            e0, e1 = 0, 1
            for M in range(nmax - a - d + 1):
                part[d + M] += c * e1
                e0, e1 = e1, ((s + t) * e1 + (d + M - 1) * e0) // (M + 1)
        e0, e1 = 0, 1                     # d = 0: the factor is F_s/s^2
        for M in range(nmax - a + 1):
            if M:
                rest[a + M] += f // s * (part[M] + Fraction(e1, s))
            e0, e1 = e1, (2 * s * e1 + (M - 1) * e0) // (M + 1)
    return values


def matched_counts(nmax):
    """[A_0(1), ..., A_nmax(1)] with A_n(1) = 2^n U_n."""
    U = [1]
    for n in range(1, nmax + 1):
        total, c = 0, 1                   # c = binom(2n-j, j); Horner scheme for the factors j!
        for j in range(n, 0, -1):
            total = j * (c * c * U[n - j] - total)
            c = c * (j * (2 * n - j + 1)) // ((2 * n - 2 * j + 2) * (2 * n - 2 * j + 1))
        U.append(total)
    return [u << n for n, u in enumerate(U)]


def fact(n):
    return loggamma(mpf(n) + 1)


def norm(n):                              # log(27^n n!)
    return n * log(mpf(27)) + fact(n)


def growth_bound(n):                      # N 4^n n! binom(3n,n)
    return log(mpf(2 * n + 1)) + n * log(mpf(4)) + fact(3 * n) - fact(2 * n) - norm(n)


def upper(n):                             # 3 e^6 N^2 27^n n! exp(-2 n^(1/3))
    return log(mpf(3)) + 6 + 2 * log(mpf(2 * n + 1)) - 2 * cbrt(mpf(n))


def lower(n):                             # N^(-11) 27^n n! exp(-20 n^(1/3))
    return -11 * log(mpf(2 * n + 1)) - 20 * cbrt(mpf(n))


def table(F, A):
    print("n | Thm 2 | N^2 A_n(1) | Thm 4 upper | A_n(1) | F_N | Thm 4 lower | main term")
    for n in (16, 32, 64, 120, 200, 400, 1000, 10**4, 10**5, 10**6):
        a = log(mpf(A[n])) - norm(n) if n < len(A) else None
        f = log(mpf(F[n])) - norm(n) if n < len(F) else None
        square = a + 2 * log(mpf(2 * n + 1)) if a is not None else None
        row = [(growth_bound(n), 1), (square, 1), (upper(n), 1), (a, 2), (f, 2),
               (lower(n), 0), (K * A1 * cbrt(mpf(n)), 1)]
        print(n, "|", " | ".join("--" if v is None else f"{float(v):.{k}f}" for v, k in row))


def fit(F, lo, hi, terms, fixed):
    """Least squares for log(F_N/(27^n n!)) = -c n^(1/3) + g log n + d0 + sum d_i n^(-i/3)."""
    rows, right = [], []
    for n in range(lo, hi + 1):
        x = cbrt(mpf(n))
        row = [log(mpf(n)), mpf(1)] + [x**-i for i in range(1, terms + 1)]
        y = log(mpf(F[n])) - norm(n)
        rows.append(row if fixed else [-x] + row)
        right.append(y - K * A1 * x if fixed else y)
    sol, _ = qr_solve(matrix(rows), matrix(right))
    return (-K * A1, sol[0], exp(sol[1])) if fixed else (sol[0], sol[1], exp(sol[2]))


if __name__ == "__main__":
    F = petal_counts(500)
    A = matched_counts(1000)
    print("F_1, F_3, ...:", F[:7])
    print("A_0(1), A_1(1), ...:", A[:7])
    for n in range(1, 501):               # Theorem 2, Theorem 3(ii) and Theorem 4 on this range
        N = 2 * n + 1
        a, f = log(mpf(A[n])) - norm(n), log(mpf(F[n])) - norm(n)
        assert F[n] <= N * N * A[n]
        assert f >= (1 - 8 * log(mpf(2)) / log(mpf(164) / 100)) * log(mpf(N)) + a
        assert lower(n) <= f <= min(growth_bound(n), upper(n))
    print("the bounds of Theorems 2, 3(ii) and 4 for F_N hold for 1 <= n <= 500")
    table(F, A)
    for terms in (3, 2, 4, 5):
        for fixed in (False, True):
            c, g, k = fit(F, 250, 500, terms, fixed)
            print(f"fit 250<=n<=500, {terms} correction terms, c {'fixed' if fixed else 'free '}:",
                  "c =", nstr(c, 7), " gamma =", nstr(g, 5), " exp(d0) =", nstr(k, 4))
