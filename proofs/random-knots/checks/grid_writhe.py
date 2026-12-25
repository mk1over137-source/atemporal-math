"""Checks for the proposition on the writhe of grid diagrams.

Run:  python3 -B grid_writhe.py > grid_writhe.txt

A grid diagram of size n visits (X_k, Y_k), (X_{k+1}, Y_k), (X_{k+1}, Y_{k+1}), with the vertical
segments above.  w is its writhe.  B counts the corners whose two segments leave to the right and
downwards or to the left and upwards, A = 2n - B, and w^ = w + (A - B) / 4.

1. Identity.  With the sawtooth s(x) = 1/2 - {x}, s(0) = 0, and
       T = sum_{i,j} [s(X_{i+1} - X_j) - s(X_{i+1} - X_{j+1})] [s(Y_j - Y_i) - s(Y_j - Y_{i+1})],
   w^ = -T.  With the partial sums of the Fourier series of s in place of s, T is the sum of
   |A_kl|^2 / (4 pi^2 k l) over 0 < |k|, |l| <= M.
2. The inequality 2 g_4 >= 1 + |w^| - n/2.  No program here computes a genus.  We test the
   consequence 1 + |w^| - n/2 <= first upper bound for 2g of alexander_degree.py, and equality for
   torus knots.
3. Exact variance of w.  By enumeration of all diagrams for n = 4, ..., 7, and for n up to 30 by
   a sum over pairs of crossings, each term an exact mean over the orders of at most six
   coordinates.  It is n (4n - 5) / 72.
4. The limit law W^ = pi^-2 sum_{k,l >= 1} (E_kl - E'_kl) / (k l): its tail probability and mean
   excess from the characteristic function prod_l z_l / sinh z_l, z_l = t / (pi l), and a
   comparison with random grids.
5. The linking number of a grid link with two components of size n (indices 0..n-1 and n..2n-1,
   uniform orders of 2n coordinates and 2n heights): the sum of the signs of the crossings of the
   vertical segments of one component with the horizontal segments of the other is -T_12(s, s),
   with the partial sums of the Fourier series it is the sum of A1_kl conj(A2_kl) / (4 pi^2 k l),
   and lk / n has variance near 1/36 and kurtosis near 81/25, the values for (W^ - W^') / 2.
"""
import itertools
import math
from fractions import Fraction
from functools import lru_cache

import numpy as np

from alexander_degree import bounds, petal_as_grid


def saw(x):
    f = x - np.floor(x)
    return np.where(f == 0, 0.0, 0.5 - f)


def writhe(X, Y):
    """w, A, B of the grid diagram with coordinates X and heights Y."""
    n = len(X)
    X1, Y1 = np.roll(X, -1), np.roll(Y, -1)
    a, b = np.sign(X1 - X), np.sign(Y1 - Y)
    # u[j, i] = 1{X_j < X_{i+1}} - 1{X_{j+1} < X_{i+1}}: horizontal segment j passes below column X_{i+1}
    u = (X[:, None] < X1[None, :]).astype(int) - (X1[:, None] < X1[None, :]).astype(int)
    # v[i, j] = 1{Y_i < Y_j} - 1{Y_{i+1} < Y_j}: vertical segment i passes the height Y_j
    v = (Y[:, None] < Y[None, :]).astype(int) - (Y1[:, None] < Y[None, :]).astype(int)
    keep = np.ones((n, n), bool)
    idx = np.arange(n)
    keep[idx, idx] = keep[idx, (idx + 1) % n] = False        # neighbours do not cross
    w = -int((u.T * v)[keep].sum())
    B = int((a == np.sign(Y - np.roll(Y, 1))).sum() + (a == b).sum())
    return w, 2 * n - B, B


def bilinear(X, Y, f, g):
    X1, Y1 = np.roll(X, -1), np.roll(Y, -1)
    fx = f(X1[None, :] - X[:, None]) - f(X1[None, :] - X1[:, None])      # [j, i]
    gy = g(Y[None, :] - Y[:, None]) - g(Y[None, :] - Y1[:, None])        # [i, j]
    return float((fx.T * gy).sum())


def partial_saw(M):
    def f(x):
        return sum(np.sin(2 * np.pi * k * x) / (np.pi * k) for k in range(1, M + 1))
    return f


def fourier(X, Y, M):
    X1 = np.roll(X, -1)
    total = 0.0
    for k in range(-M, M + 1):
        for l in range(-M, M + 1):
            if k and l:
                A = ((np.exp(2j * np.pi * k * X1) - np.exp(2j * np.pi * k * X)) * np.exp(-2j * np.pi * l * Y)).sum()
                total += abs(A) ** 2 / (4 * np.pi ** 2 * k * l)
    return total


@lru_cache(maxsize=None)
def pattern_mean(pattern):
    """E[(1{x1<x0} - 1{x2<x0}) (1{x4<x3} - 1{x5<x3})] for uniform orders, with the given coincidences."""
    m = max(pattern) + 1
    total = 0
    for order in itertools.permutations(range(m)):
        x = [order[p] for p in pattern]
        total += ((x[1] < x[0]) - (x[2] < x[0])) * ((x[4] < x[3]) - (x[5] < x[3]))
    return Fraction(total, math.factorial(m))


def canonical(indices):
    seen = {}
    return tuple(seen.setdefault(i, len(seen)) for i in indices)


def exact_variance(n):
    """E w^2 as a sum over pairs of crossings (vertical i, horizontal j), with i = 0 for the first."""
    total = Fraction(0)
    i = 0
    for j in range(n):
        if j in (i, (i + 1) % n):
            continue
        for i2 in range(n):
            for j2 in range(n):
                if j2 in (i2, (i2 + 1) % n):
                    continue
                ex = pattern_mean(canonical([(i + 1) % n, j, (j + 1) % n, (i2 + 1) % n, j2, (j2 + 1) % n]))
                if ex:
                    # heights: 1{Y_i < Y_j} - 1{Y_{i+1} < Y_j}
                    total += ex * pattern_mean(canonical([j, i, (i + 1) % n, j2, i2, (i2 + 1) % n]))
    return n * total


def enumerated_variance(n):
    perms = np.array(list(itertools.permutations(range(n))), dtype=np.int8)
    idx = np.arange(n)
    second = count = 0
    for X in perms[perms[:, 0] == 0]:                 # one diagram from every class of cyclic shifts
        X1 = np.roll(X, -1)
        u = (X[:, None] < X1[None, :]).astype(np.int16) - (X1[:, None] < X1[None, :]).astype(np.int16)
        ut = u.T.copy()
        ut[idx, idx] = 0
        ut[idx, (idx + 1) % n] = 0
        Y, Y1 = perms, np.roll(perms, -1, axis=1)
        v = (Y[:, :, None] < Y[:, None, :]).astype(np.int16) - (Y1[:, :, None] < Y[:, None, :]).astype(np.int16)
        w = (v * ut[None]).sum(axis=(1, 2)).astype(np.int64)
        assert int(w.sum()) == 0
        second += int((w * w).sum())
        count += len(perms)
    return Fraction(second, count)


def link_parts(X, Y, n, f=None):
    """Signed crossings (vertical of the first component, horizontal of the second), the same with
    the components exchanged, and the two bilinear sums with f in place of the sawtooth."""
    idx = np.arange(2 * n)
    succ = np.where(idx < n, (idx + 1) % n, n + (idx - n + 1) % n)
    X1, Y1 = X[succ], Y[succ]
    u = (X[:, None] < X1[None, :]).astype(int) - (X1[:, None] < X1[None, :]).astype(int)      # [j, i]
    v = (Y[:, None] < Y[None, :]).astype(int) - (Y1[:, None] < Y[None, :]).astype(int)        # [i, j]
    c = -(u.T * v)                                                                            # [i, j]
    signs = int(c[:n, n:].sum()), int(c[n:, :n].sum())
    if f is None:
        return signs
    fx = f(X1[None, :] - X[:, None]) - f(X1[None, :] - X1[:, None])      # [j, i]
    gy = f(Y[None, :] - Y[:, None]) - f(Y[None, :] - Y1[:, None])        # [i, j]
    t = fx.T * gy
    return signs, (float(t[:n, n:].sum()), float(t[n:, :n].sum()))


def link_fourier(X, Y, n, M):
    idx = np.arange(2 * n)
    succ = np.where(idx < n, (idx + 1) % n, n + (idx - n + 1) % n)
    X1 = X[succ]
    total = 0.0
    for k in range(-M, M + 1):
        for l in range(-M, M + 1):
            if k and l:
                a = (np.exp(2j * np.pi * k * X1) - np.exp(2j * np.pi * k * X)) * np.exp(-2j * np.pi * l * Y)
                total += (a[:n].sum() * np.conj(a[n:].sum())).real / (4 * np.pi ** 2 * k * l)
    return total


def log_phi(t, L=2000):
    l = np.arange(1, L + 1)
    tail2 = np.pi ** 2 / 6 - (1 / l ** 2).sum()
    tail4 = np.pi ** 4 / 90 - (1 / l ** 4.0).sum()
    out = np.empty(len(t))
    for start in range(0, len(t), 1000):                # in pieces, to keep the memory small
        piece = t[start:start + 1000]
        z = piece[:, None] / (np.pi * l[None, :])
        small = z < 1e-3
        zz = np.where(small, 1.0, z)
        lg = np.where(small, -z * z / 6 + z ** 4 / 180, np.log(zz) - zz - np.log1p(-np.exp(-2 * zz)) + np.log(2))
        out[start:start + 1000] = lg.sum(1) - piece ** 2 / (6 * np.pi ** 2) * tail2 + piece ** 4 / (180 * np.pi ** 4) * tail4
    return out


def simpson(y, h):
    assert len(y) % 2 == 1
    return h / 3 * (y[0] + y[-1] + 4 * y[1:-1:2].sum() + 2 * y[2:-1:2].sum())


def limit_law():
    h = 0.002
    t = np.arange(1, 100001) * h                       # up to t = 200
    phi = np.exp(log_phi(t))
    assert phi[-1] < 1e-30

    def tail(c):                                       # P(|W^| > c) = 1 - (2/pi) int sin(ct) phi(t) / t dt
        y = np.concatenate([[c], np.sin(c * t) / t * phi])
        return 1 - 2 / np.pi * simpson(y, h)

    # E |W^| = (2/pi) int (1 - phi(t)) / t^2 dt, with (1 - phi) / t^2 -> 1/36 at 0 and the rest of the integral 1/T
    y = np.concatenate([[1 / 36], (1 - phi) / t ** 2])
    mean_abs = 2 / np.pi * (simpson(y, h) + 1 / t[-1])
    cs = np.linspace(0, 0.5, 201)
    p = np.array([1.0] + [tail(c) for c in cs[1:]])
    excess = mean_abs - simpson(p, cs[1] - cs[0])      # E (|W^| - 1/2)^+
    return tail(0.5), excess / 2, mean_abs


def main():
    rng = np.random.default_rng(2026)

    worst = 0.0
    for _ in range(2000):
        n = int(rng.integers(3, 41))
        X, Y = rng.permutation(n) / n, rng.permutation(n) / n
        w, A, B = writhe(X, Y)
        worst = max(worst, abs(w + (A - B) / 4 + bilinear(X, Y, saw, saw)))
    assert worst < 1e-9
    worst2 = 0.0
    for _ in range(100):
        n = int(rng.integers(3, 25))
        X, Y = rng.random(n), rng.random(n)
        f = partial_saw(5)
        worst2 = max(worst2, abs(bilinear(X, Y, f, f) - fourier(X, Y, 5)))
    assert worst2 < 1e-9
    print("1. Identity w^ = w + (A - B)/4 = -T: 2000 random grid diagrams of size 3 to 40,")
    print(f"   largest error {worst:.1e}.  With the partial sums up to M = 5 of the Fourier series, T is the")
    print(f"   sum of |A_kl|^2 / (4 pi^2 k l): 100 diagrams, largest error {worst2:.1e}.  Passed.")

    equal = total = 0
    for _ in range(1500):
        n = int(rng.integers(4, 61))
        X, Y = rng.permutation(n).astype(float), rng.permutation(n).astype(float)
        w, A, B = writhe(X, Y)
        lower = 1 + abs(w + (A - B) / 4) - n / 2
        first = bounds(X, Y)[3]
        assert lower <= first
        total += 1
        equal += lower == first
    print()
    print(f"2. 1 + |w^| - n/2 <= first upper bound for 2g: {total} random grid diagrams of size 4 to 60,")
    print(f"   no violation, {equal} equalities.")
    for n in range(2, 8):
        N = 2 * n + 1
        X, Y = petal_as_grid([n * i % N for i in range(N)])
        w, A, B = writhe(X, Y)
        assert 1 + abs(w + (A - B) / 4) - N / 2 == n * (n - 1) == bounds(X, Y)[3], (n, w, A, B)
    print("   Torus knots of type (n, n + 1), n = 2 to 7, in the grid form of their petal diagrams:")
    print("   1 + |w^| - N/2 = n (n - 1), twice the genus.  Passed.")

    print()
    print("3. Variance of the writhe of a uniformly random grid diagram of size n.")
    for n in range(4, 8):
        assert enumerated_variance(n) == Fraction(n * (4 * n - 5), 72)
    print("   All diagrams, n = 4 to 7: n (4n - 5) / 72.")
    for n in range(4, 31):
        assert exact_variance(n) == Fraction(n * (4 * n - 5), 72), n
    print("   Sum over pairs of crossings with exact means, n = 4 to 30: n (4n - 5) / 72.  Passed.")
    print("   (n^2 / 18 is the leading term.)")

    p, half_excess, mean_abs = limit_law()
    print()
    print("4. Limit law W^: variance 1/18, kurtosis 87/25 = 3.48.")
    print(f"   P(|W^| > 1/2) = {p:.4f},  (1/2) E (|W^| - 1/2)^+ = {half_excess:.5f},  E |W^| = {mean_abs:.4f}.")
    print("   Random grid diagrams (independent uniform coordinates):")
    print("   n     samples  18 var / n^2   kurtosis   P(|w| > n/2)       E |w| / n")
    for n, samples in ((100, 20000), (400, 4000)):
        ws = np.empty(samples)
        for s in range(samples):
            ws[s] = writhe(rng.random(n), rng.random(n))[0] / n
        var = ws.var()
        kurt = ((ws - ws.mean()) ** 4).mean() / var ** 2
        q = (abs(ws) > 0.5).mean()
        print(f"   {n:<5} {samples:<8} {18 * var:<14.3f} {kurt:<10.2f} {q:.4f} +- {math.sqrt(q * (1 - q) / samples):.4f}"
              f"   {abs(ws).mean():.4f} +- {abs(ws).std() / math.sqrt(samples):.4f}")
        assert abs(18 * var / (1 - 5 / (4 * n)) - 1) < 0.08 and abs(q - p) < 0.012

    worst = worst2 = 0.0
    for _ in range(300):
        n = int(rng.integers(2, 21))
        X, Y = rng.permutation(2 * n) / (2 * n), rng.permutation(2 * n) / (2 * n)
        signs, sums = link_parts(X, Y, n, saw)
        assert (signs[0] + signs[1]) % 2 == 0
        worst = max(worst, abs(signs[0] + sums[0]), abs(signs[1] + sums[1]))
    for _ in range(60):
        n = int(rng.integers(2, 13))
        X, Y = rng.random(2 * n), rng.random(2 * n)
        f = partial_saw(5)
        sums = link_parts(X, Y, n, f)[1]
        worst2 = max(worst2, abs(sums[0] - link_fourier(X, Y, n, 5)))
    assert worst < 1e-9 and worst2 < 1e-9
    print()
    print("5. Grid links with two components of size n: 300 random links with n = 2 to 20, the signed")
    print(f"   crossings between the components are -T_12(s, s) and -T_21(s, s), largest error {worst:.1e},")
    print(f"   and their sum is even.  Fourier form with M = 5: 60 links, largest error {worst2:.1e}.  Passed.")
    n, samples = 100, 20000
    lks = np.empty(samples)
    for s in range(samples):
        a, b = link_parts(rng.random(2 * n), rng.random(2 * n), n)
        lks[s] = (a + b) / 2 / n
    var = lks.var()
    kurt = ((lks - lks.mean()) ** 4).mean() / var ** 2
    print(f"   n = {n}, {samples} random links: 36 var(lk / n) = {36 * var:.3f}, kurtosis {kurt:.2f}")
    print("   (limit: 1 and 81/25 = 3.24).")
    assert abs(36 * var - 1) < 0.06 and abs(kurt - 3.24) < 0.25


if __name__ == "__main__":
    main()
