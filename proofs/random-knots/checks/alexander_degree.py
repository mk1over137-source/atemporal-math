"""Genus bounds from grid diagrams for random grid and petal knots (Proposition 20).

For a grid diagram of size N let w(i, j) be the winding number of the knot
around the lattice point (i, j).  The determinant of the N x N matrix with
entries t^w(i, j) is, up to sign and a power of t, (1 - t)^(N - 1) times the
Alexander polynomial.  Grid homology gives more: with

    m-, m+    = the smallest and the largest value of sum_i w(i, s(i)) over all permutations s,
    theta     = the sum over the 2N vertices of the mean of w at the four points around the vertex,
    first     = min(theta - 2 m-, 2 m+ - theta), minus N - 1,
    matchings = m+ - m-, minus N - 1,
    columns   = sum over the columns i of (max_j w(i, j) - min_j w(i, j)), minus N - 1,

we have  breadth of the Alexander polynomial <= 2 genus <= first <= matchings <= columns
<= floor(N^2 / 4) - (N - 1).
A petal diagram with N = 2n + 1 petals is a grid diagram of size N: the arc that
joins the strands i and i + 1 stands in column i/2 for even i and in column
n + (i + 1)/2 for odd i, and the rows are the heights.  This program

1. checks the determinant formula and the grid form of a petal diagram: for
   small grids the polynomial is symmetric, has the value +-1 at t = 1, and its
   second Conway coefficient is the Casson invariant computed from the
   crossings of the grid diagram (loops.py) or of the petal diagram (knots.py),
   and for the torus knots of type (n, n + 1) all bounds are equalities;
2. computes the breadth and the upper bounds for random grids of size 50,
   100, 200 and 400 and random petal diagrams with 51, 101 and 201 petals.
   The bounds are computed for 400 diagrams of each size and the breadth for
   the first of them.

All coefficients are computed modulo the prime 998244353.  A coefficient that
is not zero modulo the prime is not zero, so the breadth found is a lower bound
for the true breadth; the upper bounds do not depend on the prime.  That the
breadth is at most "first" tests the constant theta.  No genus is computed.

The determinants are evaluated by alexander_det.c, which is compiled with cc
into a temporary folder.  Size 400 takes about five minutes per sample.
Run: python3 -B alexander_degree.py > alexander_degree.txt
"""
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment

from knots import casson, petal_diagram
from loops import grid

P = 998244353
SIZES = [("grid", 50, 100), ("grid", 100, 100), ("grid", 200, 40), ("grid", 400, 8),
         ("petal", 51, 100), ("petal", 101, 100), ("petal", 201, 40)]
HERE = Path(__file__).resolve().parent
BOUNDS = 400                      # diagrams of each size for the upper bounds


def winding(X, Y):
    """w[i, j]: winding number around the point just left of column i and below row j."""
    n = len(X)
    X, Y = np.argsort(np.argsort(X)), np.argsort(np.argsort(Y))
    step = np.zeros((n + 1, n + 1), int)
    # the vertical segment in column X[k+1] runs from height Y[k] to height Y[k+1]
    for column, a, b in zip(np.roll(X, -1), Y, np.roll(Y, -1)):
        if b > a:
            step[column + 1, a + 1:b + 1] += 1
        else:
            step[column + 1, b + 1:a + 1] -= 1
    return np.cumsum(step, 0), X, Y


def bounds(X, Y):
    """The winding numbers, m-, m+ and the three upper bounds for twice the genus."""
    n = len(X)
    full, xr, yr = winding(X, Y)
    W = full[:n, :n]
    assert not full[n].any() and not full[:, n].any()
    theta4 = 0                                   # four times theta
    for x, y in zip(np.concatenate([xr, np.roll(xr, -1)]), np.concatenate([yr, yr])):
        theta4 += int(full[x:x + 2, y:y + 2].sum())
    assert theta4 % 4 == 0
    theta = theta4 // 4
    r, c = linear_sum_assignment(W)
    low = int(W[r, c].sum())
    r, c = linear_sum_assignment(-W)
    high = int(W[r, c].sum())
    columns = int((W.max(1) - W.min(1)).sum()) - (n - 1)
    first = min(theta - 2 * low, 2 * high - theta) - (n - 1)
    matchings = high - low - (n - 1)
    assert 0 <= first <= matchings <= columns <= n * n // 4 - (n - 1)
    return W, low, high, first, matchings, columns


def petal_as_grid(heights):
    """The grid diagram of a petal diagram: columns of the arcs, and the heights."""
    N = len(heights)
    X = np.empty(N)
    for i in range(N):                  # the arc from strand i to strand i + 1 stands in column X[i + 1]
        X[(i + 1) % N] = i // 2 if i % 2 == 0 else i // 2 + (N + 1) // 2
    return X, np.asarray(heights, float)


def inverse_transform(values):
    """Coefficients of the polynomial of degree < N with the given values at the powers of g."""
    N = len(values)
    root = pow(pow(3, (P - 1) // N, P), P - 2, P)

    def rec(a, w):
        if len(a) == 1:
            return a
        even, odd = rec(a[0::2], w * w % P), rec(a[1::2], w * w % P)
        m, out, x = len(even), [0] * len(a), 1
        for i in range(m):
            y = x * odd[i] % P
            out[i], out[i + m] = (even[i] + y) % P, (even[i] - y) % P
            x = x * w % P
        return out

    inv = pow(N, P - 2, P)
    return [x * inv % P for x in rec([int(v) for v in values], root)]


def alexander(X, Y, helper):
    """Coefficients modulo P of the Alexander polynomial, and the three upper bounds for twice the genus."""
    n = len(X)
    W, low, high, first, matchings, columns = bounds(X, Y)
    N = 1
    while N <= high - low:
        N *= 2
    text = f"{n} {N}\n" + " ".join(map(str, W.ravel()))
    values = subprocess.run([helper], input=text, capture_output=True, text=True, check=True).stdout.split()
    assert len(values) == N
    coefficients = inverse_transform(values)
    poly = [coefficients[(low + i) % N] for i in range(high - low + 1)]
    assert all(coefficients[(low + i) % N] == 0 for i in range(high - low + 1, N))
    for _ in range(n - 1):                       # divide by 1 - t
        total, quotient = 0, []
        for x in poly:
            total = (total + x) % P
            quotient.append(total)
        assert quotient[-1] == 0
        poly = quotient[:-1]
    start = next(i for i, x in enumerate(poly) if x)
    stop = max(i for i, x in enumerate(poly) if x)
    poly = poly[start:stop + 1]
    value = sum(poly) % P
    assert value in (1, P - 1) and poly == poly[::-1], "not an Alexander polynomial"
    if value != 1:
        poly = [(P - x) % P for x in poly]
    assert len(poly) - 1 <= first
    return poly, first, matchings, columns


def diagram(model, n, index):
    rng = np.random.default_rng([n, index])
    return (rng.random(n), rng.random(n)) if model == "grid" else petal_as_grid(rng.random(n))


def sample(job):
    model, n, index, helper = job
    if helper is None:
        return (model, n, None) + bounds(*diagram(model, n, index))[3:]
    poly, first, matchings, columns = alexander(*diagram(model, n, index), helper)
    return model, n, len(poly) - 1, first, matchings, columns


def conway2(poly):
    signed = [x - P if x > P // 2 else x for x in poly]
    half = (len(signed) - 1) // 2
    return sum((i - half) ** 2 * x for i, x in enumerate(signed)) // 2


def cell(values, n):
    values = np.asarray(values, float) / n ** 1.5
    return f"{values.mean():.3f} +- {values.std(ddof=1) / len(values) ** .5:.3f}"


def main():
    with tempfile.TemporaryDirectory() as folder:
        helper = str(Path(folder) / "alexander_det")
        subprocess.run(["cc", "-O2", "-o", helper, str(HERE / "alexander_det.c")], check=True)

        rng = np.random.default_rng(1)
        knotted = 0
        for _ in range(60):
            n = int(rng.integers(5, 13))
            X, Y = rng.random(n), rng.random(n)
            poly = alexander(X, Y, helper)[0]
            assert conway2(poly) == grid(X, Y)
            knotted += len(poly) > 1
        print(f"1. Determinant formula: for 60 random grids of size 5 to 12 ({knotted} with a nontrivial polynomial)")
        print("   the polynomial is symmetric, is +-1 at t = 1, and its second Conway coefficient equals the")
        print("   Casson invariant of the grid diagram. Passed.")
        knotted = 0
        for _ in range(60):
            n = 2 * int(rng.integers(2, 7)) + 1
            heights = rng.random(n)
            poly = alexander(*petal_as_grid(heights), helper)[0]
            assert conway2(poly) == casson(*petal_diagram(list(heights)))
            knotted += len(poly) > 1
        print(f"   Grid form of a petal diagram: for 60 random petal diagrams with 5 to 13 petals ({knotted} with a")
        print("   nontrivial polynomial) the same holds with the Casson invariant of the petal diagram. Passed.")
        for n in range(2, 8):
            N = 2 * n + 1
            poly, first, matchings, columns = alexander(*petal_as_grid([n * i % N for i in range(N)]), helper)
            assert len(poly) - 1 == first == matchings == columns == N * N // 4 - (N - 1) == n * (n - 1)
        print("   Torus knots of type (n, n + 1), n = 2 to 7, as petal diagrams with the heights n i mod 2n + 1:")
        print("   breadth = first = matchings = columns = floor(N^2 / 4) - (N - 1) = n (n - 1), twice the genus. Passed.")
        print()
        print("2. Random grid diagrams of size N and random petal diagrams with N petals.")
        print("   Means divided by N^1.5, with standard errors. breadth: of the Alexander polynomial, on the given")
        print(f"   number of samples; first, matchings, columns: the upper bounds for twice the genus, on {BOUNDS} samples.")
        print()
        print("   model  N    samples  smallest breadth/N  breadth         first           matchings       columns")
        jobs = [(model, n, index, helper if index < count else None)
                for model, n, count in SIZES for index in range(BOUNDS)]
        with Pool(4) as pool:
            results = pool.map(sample, jobs, chunksize=1)
        for model, n, count in SIZES:
            rows = [r[2:] for r in results if r[:2] == (model, n)]
            assert len(rows) == BOUNDS
            breadth = [r[0] for r in rows if r[0] is not None]
            assert len(breadth) == count and all(r[0] is None or r[0] <= r[1] for r in rows)
            first, matchings, columns = np.array([r[1:] for r in rows], float).T
            assert columns.mean() < 4 * 2 ** .5 * n ** 1.5
            print(f"   {model:<6} {n:<4} {count:<8} {min(breadth) / n:<19.2f} {cell(breadth, n):<15} {cell(first, n):<15} "
                  f"{cell(matchings, n):<15} {cell(columns, n)}")
            sys.stdout.flush()
        print()
        print("   In every sample: breadth <= first <= matchings <= columns <= floor(N^2 / 4) - (N - 1).")
        print("   Every mean of columns is below 4 sqrt(2) N^1.5, the bound proved in the paper. Passed.")


if __name__ == "__main__":
    main()
