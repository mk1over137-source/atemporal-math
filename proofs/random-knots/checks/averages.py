"""Two predictions for the Conway coefficient a_4.

Petals: petal_average.txt lists exact sums of a_4 over all petal diagrams.
E a_4 is a polynomial of degree four in n that vanishes at n = 0, 1, 2.  The
values at n = 3 and 4 fix it, the value at n = 5 tests the degree, and its
leading coefficient must be the moment formula of Theorem 1.

Braids: E a_2 and E a_4 for closures of uniform words in the 3-braid group,
conditioned on a knot, from the Burau representation, against Theorem 4.
"""
import itertools
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from moments import grid_trace, moment, petal_trace


def one_circle(chords):
    """Weight system of a_m: 1 if smoothing all m chords leaves one circle."""
    points = sorted(p for c in chords for p in c)
    place = {p: i for i, p in enumerate(points)}
    other = {}
    for a, b in chords:
        other[place[a]], other[place[b]] = place[b], place[a]
    i = steps = 0
    while True:
        i, steps = other[(i + 1) % len(points)], steps + 1
        if i == 0:
            return int(steps == len(points))


A2, A4 = (2, one_circle), (4, one_circle)


def petals():
    mean = {}
    for line in Path(__file__).with_name("petal_average.txt").read_text().splitlines():
        n, count, _, a4, _ = map(int, line.split())
        old = mean.get(n, (0, 0))
        mean[n] = (old[0] + a4, old[1] + count)
    for n, (_, count) in mean.items():
        assert count == math.factorial(2 * n), "incomplete enumeration"
    mean = {n: F(*v) for n, v in mean.items()}
    print("petals: E a_4 for n = 2, 3, 4, 5:", ", ".join(str(mean[n]) for n in (2, 3, 4, 5)))
    y3, y4 = mean[3] / 6, mean[4] / 24  # E a_4 = n(n-1)(n-2)(p n + q)
    p, q = y4 - y3, 4 * y3 - 3 * y4
    print(f"   from n = 3, 4: E a_4 = n(n-1)(n-2)({p} n + {q})")
    print("   value at n = 5:", "equal" if 60 * (5 * p + q) == mean[5] else "DIFFERENT")
    print(f"   leading coefficient {p}, moment formula {moment([A4], petal_trace, False)}")
    print(f"   moment formula for grids {moment([A4], grid_trace, True)}")


SIZE = 6  # power series in z modulo z^6


def times(a, b):
    return np.array([a[:k + 1] @ b[k::-1] for k in range(SIZE)])


def operator(x):
    return np.array([[x[i - j] if i >= j else 0 for j in range(SIZE)] for i in range(SIZE)])


def braids(lengths):
    one, z, none = np.eye(SIZE)[0], np.eye(SIZE)[1], np.zeros(SIZE)
    root = np.array([1, 0, 1 / 8, 0, -1 / 128, 0])  # sqrt(1 + z^2/4)
    s, r = root + z / 2, root - z / 2  # s - 1/s = z and r = 1/s
    t, u = times(s, s), times(r, r)
    burau = [[[-t, one], [none, one]], [[one, none], [t, -t]]]
    perms = list(itertools.permutations(range(3)))
    step = np.zeros((24 * SIZE,) * 2)

    def at(p, c):
        return slice((4 * p + c) * SIZE, (4 * p + c + 1) * SIZE)

    for i, ((a, b), (c, d)) in enumerate(burau):
        inverse = [[times(x, -u) for x in row] for row in ((d, -b), (-c, a))]
        for m, up, down in (([[a, b], [c, d]], s, r), (inverse, r, s)):
            for p, perm in enumerate(perms):
                image = list(perm)
                image[i], image[i + 1] = image[i + 1], image[i]
                q = perms.index(tuple(image))
                for x in range(2):
                    for y in range(2):
                        step[at(q, y), at(p, x)] += operator(times(m[x][y], down)) / 4
                step[at(q, 2), at(p, 2)] += operator(up) / 4
                step[at(q, 3), at(p, 3)] += operator(down) / 4

    kappa = 1 / 12
    pairs = list(itertools.combinations(range(3), 2))

    def weight(letters):
        m = len(letters)
        return one_circle([(i * m + h, j * m + h) for h, (i, j) in enumerate(letters)])

    limit2 = kappa / 2 * sum(weight([a, a]) for a in pairs)
    limit4 = (kappa / 2) ** 2 / 2 * sum(weight([a, a, b, b]) for a in pairs for b in pairs)
    print(f"closed 3-braids: limits of E a_2 / l and E a_4 / l^2 from Theorem 4: {limit2:.7f}, {limit4:.7f}")
    knots = [perms.index(p) for p in ((1, 2, 0), (2, 0, 1))]
    for length in lengths:
        first, second = np.zeros(24 * SIZE), np.zeros(24 * SIZE)
        for c in (0, 2, 3):
            first[at(0, c)] = one
        second[at(0, 1)] = one
        for _ in range(length):
            first, second = step @ first, step @ second
        # (s^e + s^-e - s^-e tr Burau) / (t + 1 + 1/t) is the Conway polynomial
        total = sum(first[at(q, 2)] + first[at(q, 3)] - first[at(q, 0)] - second[at(q, 1)] for q in knots)
        value = np.linalg.solve(operator(3 * one + times(z, z)), total)
        value /= value[0]
        print(f"   l={length}: {value[2] / length:.7f}, {value[4] / length ** 2:.7f}")


if __name__ == "__main__":
    petals()
    braids((100, 200, 400, 800, 1600))
