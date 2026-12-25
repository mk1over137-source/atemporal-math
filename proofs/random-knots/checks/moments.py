"""Moments of the limits L_v from the formula of Theorem 1(b).

E L_v = 1/(2^m m!) * sum over pairings P of 2m points of W_v(D_P) tau(P),
where tau(P) is a product over the cycles formed by P and the pairs
{1,2},{3,4},...  Applied to products of invariants it gives all moments.
For the petal and grid models tau(P) is rational.  Known values:
Even-Zohar, Hass, Linial, Nowik (petals) and Even-Zohar's survey (grids).
The last test compares the polygon model, where nothing was known, with a
simulation.
"""
import itertools
import multiprocessing
from fractions import Fraction as F
from math import factorial

import numpy as np

from knots import casson, polygon_diagram

BERNOULLI = {2: F(1, 6), 4: F(-1, 30), 6: F(1, 42), 8: F(-1, 30)}


def zeta(r):
    """zeta(r) / pi^r for even r."""
    return abs(BERNOULLI[r]) * F(2) ** (r - 1) / factorial(r)


def petal_trace(r):  # eigenvalues i/(pi k), k a nonzero integer
    return F(0) if r % 2 else 2 * (-1) ** (r // 2) * zeta(r)


def grid_trace(r):  # eigenvalues 1/(2 pi^2 k l), k and l nonzero integers
    return F(0) if r % 2 else 4 * zeta(r) ** 2 / F(2) ** r


def pairings(points):
    if not points:
        yield []
        return
    for i in range(1, len(points)):
        for rest in pairings(points[1:i] + points[i + 1:]):
            yield [(points[0], points[i])] + rest


def crossings(chords):
    return sum(a < x < b < y or x < a < y < b for (a, b), (x, y) in itertools.combinations(chords, 2))


V2 = (2, lambda chords: int(crossings(chords) == 1))
V3 = (3, lambda chords: {3: 2, 2: 1}.get(crossings(chords), 0))


def weight(chords, factors):
    """Weight system of a product of invariants."""
    if not factors:
        return 1
    (m, w), rest = factors[0], factors[1:]
    return sum(w(s) * weight([c for c in chords if c not in s], rest)
               for s in itertools.combinations(chords, m) if w(s))


def cycles(P, size):
    """Cycle lengths and the number of chords passed against their direction."""
    step = {a: (b, 0) for a, b in P} | {b: (a, 1) for a, b in P}
    seen, lengths, against = set(), [], 0
    for start in range(0, size, 2):
        if start in seen:
            continue
        p, n = start, 0
        while True:
            q, back = step[p]
            seen |= {p, q}
            against += back
            n += 1
            p = q ^ 1
            if p == start:
                break
        lengths.append(n)
    return lengths, against


def moment(factors, trace, symmetric):
    m = sum(k for k, _ in factors)
    total = F(0)
    for P in pairings(list(range(2 * m))):
        lengths, against = cycles(P, 2 * m)
        value = F(1 if symmetric else (-1) ** against)
        for n in lengths:
            value *= trace(n)
        if value:
            total += value * weight(P, factors)
    return total / 2 ** m / factorial(m)


def triangle_linking(P, Q):
    """Linking numbers of arrays of triangles P, Q of shape (k, 3, 3)."""
    total = np.zeros(len(P))
    for i in range(3):
        a, d = P[:, i], P[:, (i + 1) % 3] - P[:, i]
        for j in range(3):
            b, e = Q[:, j], Q[:, (j + 1) % 3] - Q[:, j]
            r, den = b - a, d[:, 0] * e[:, 1] - d[:, 1] * e[:, 0]
            s = (r[:, 0] * e[:, 1] - r[:, 1] * e[:, 0]) / den
            t = (r[:, 0] * d[:, 1] - r[:, 1] * d[:, 0]) / den
            hit = (s > 0) & (s < 1) & (t > 0) & (t < 1)
            top = a[:, 2] + s * d[:, 2] > b[:, 2] + t * e[:, 2]
            total += hit * np.sign(den) * np.where(top, 1, -1)
    return total / 2


def polygon_square(count, rng):
    """E Lambda^2 for Gaussian vertices, by Monte Carlo with two copies."""
    x, y, x1, y1 = rng.normal(size=(4, count, 3))
    f = [triangle_linking(np.stack([x, y, rng.normal(size=(count, 3))], 1),
                          np.stack([x1, y1, rng.normal(size=(count, 3))], 1)) for _ in range(2)]
    return f[0] * f[1]


def polygon_means(args):
    n, count, seed = args
    rng = np.random.default_rng(seed)
    v = [casson(*polygon_diagram(rng.normal(size=(n, 3)))) for _ in range(count)]
    return n, count, np.mean(v), np.std(v) / count ** .5


def main():
    known = {("petals", "v2"): F(1, 24), ("petals", "v2^2"): F(7, 960), ("petals", "v2^3"): F(5119, 2419200),
             ("petals", "v3"): F(0), ("petals", "v3^2"): F(4649, 2721600), ("grids", "v2"): F(1, 288),
             ("grids", "v2^2"): F(7, 194400) + F(1, 288) ** 2}
    for model, trace, symmetric in (("petals", petal_trace, False), ("grids", grid_trace, True)):
        for name, factors in (("v2", [V2]), ("v2^2", [V2] * 2), ("v2^3", [V2] * 3),
                              ("v3", [V3]), ("v3^2", [V3] * 2)):
            value = moment(factors, trace, symmetric)
            old = known.get((model, name))
            note = "" if old is None else f"; published value {old}, " + ("equal" if old == value else "DIFFERENT")
            print(f"{model}: moment of {name} = {value}{note}")

    rng = np.random.default_rng(7)
    s = np.concatenate([polygon_square(500000, rng) for _ in range(16)])
    print(f"Gaussian polygons: E Lambda^2 / 8 = {s.mean() / 8:.6f} +- {s.std() / len(s) ** .5 / 8:.6f}")
    jobs = [(16, 30000, 1), (32, 10000, 2), (32, 10000, 3), (64, 2500, 4), (64, 2500, 5), (64, 2500, 6)]
    with multiprocessing.Pool() as pool:
        rows = pool.map(polygon_means, jobs, chunksize=1)
    n = np.array([r[0] for r in rows], float)
    mean, err = np.array([r[2] for r in rows]), np.array([r[3] for r in rows])
    for k in (16, 32, 64):
        w = err[n == k] ** -2
        print(f"   n={k}: mean of v_2 / n^2 = {(w @ mean[n == k]) / w.sum() / k ** 2:.6f} +- {w.sum() ** -.5 / k ** 2:.6f}")
    A = np.stack([n ** 2, n, np.ones_like(n)], 1) / err[:, None]
    cov = np.linalg.inv(A.T @ A)
    print(f"   leading coefficient of the quadratic fit {(cov @ A.T @ (mean / err))[0]:.6f} +- {cov[0, 0] ** .5:.6f}")


if __name__ == "__main__":
    main()
