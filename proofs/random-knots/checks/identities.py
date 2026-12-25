"""Exact tests of single steps of the proofs in small cases."""
import itertools
import random
from collections import Counter
from fractions import Fraction

import numpy as np

from knots import (braid_diagram, casson, conway, even_sequences, petal_diagram,
                   two_bridge_diagram)
import loops
from loops import (alternating, casson_polygon, grid, linking, petals, rectangle,
                   rectangles, triangle, triangles)


def sgn(t):
    return int(t > 0) - int(t < 0)


def interleave(a, b, c, d):
    return (sgn(b - c) - sgn(b - d) - sgn(a - c) + sgn(a - d)) // 2


def loop_tests(name, value, draw, reverse, link, sizes):
    """Lemma on more than 2m loops, the product formula and the reversal identity."""
    five, four, back = sizes
    print(f"{name}: Phi of 5 loops nonzero in",
          sum(alternating(value, [draw() for _ in range(5)]) != 0 for _ in range(five)), f"of {five}, of 6 loops in",
          sum(alternating(value, [draw() for _ in range(6)]) != 0 for _ in range(five // 4)), f"of {five // 4}")
    bad = nonzero = 0
    for _ in range(four):
        z = [draw() for _ in range(4)]
        g = alternating(value, z)
        nonzero += g != 0
        bad += g != link(z, 0, 2) * link(z, 1, 3)
    print(f"{name}: Phi of 4 loops differs from lk(1,3) lk(2,4) in {bad} of {four} ({nonzero} values nonzero)")
    bad = nonzero = 0
    for s in (1, 2, 3, 4):
        for _ in range(back):
            z = [draw() for _ in range(s)]
            i = random.randrange(s)
            first, second = reverse(z[i])
            once = alternating(value, z) + alternating(value, z[:i] + [second] + z[i + 1:])
            nonzero += once != 0
            bad += once != -alternating(value, z[:i] + [first, second] + z[i + 1:])
    print(f"{name}: reversal identity fails in {bad} of {4 * back} ({nonzero} values nonzero)")


def spaced_triangles(z, rng):
    """The product of triangles with random spacings and shifts, in the same order."""
    t = loops.SHORT * np.sort(rng.random(2 * len(z)))
    s = loops.TINY * np.sort(rng.random(len(z)))
    points = [p for k, (x, y) in enumerate(z) for p in (
        loops.BASE + t[2 * k] * loops.ALONG, x + s[k] * loops.ASIDE[::-1],
        y + s[k] * loops.ASIDE[::-1], loops.BASE + t[2 * k + 1] * loops.ALONG)]
    return casson_polygon(points + [loops.BASE + loops.SHORT / 2 * loops.ALONG
                                    + loops.SHORT ** 2 * loops.ASIDE])


def base_tests():
    """The order of the loops matters, the spacings do not, the direction of I does."""
    rng = np.random.default_rng(2)
    bad = nonzero = 0
    for _ in range(1000):
        p = rng.random((6, 3))
        i = [(a, b) for a, b in rng.integers(6, size=(6, 2)) if a != b]
        z = [(p[a], p[b]) for a, b in i]
        v = triangles(z)
        nonzero += v != 0
        bad += v != spaced_triangles(z, rng)
    print(f"polygons: other spacings of the same loops change v_2 in {bad} of 1000 ({nonzero} values nonzero)")
    z = [(np.array((.25, .60, .02)), np.array((.77, .18, .81))),
         (np.array((.36, .74, .22)), np.array((.45, .27, .70)))]
    along, values = loops.ALONG, []
    for loops.ALONG in (along, -along):
        values.append(triangles(z))
    loops.ALONG = along
    print("polygons: v_2 of a product of two loops for the direction of I and its opposite:", *values)


def main():
    random.seed(1)
    rng = np.random.default_rng(1)

    for n in (2, 3):
        values = [casson(*petal_diagram((0,) + p)) for p in itertools.permutations(range(1, 2 * n + 1))]
        print(f"petals {2*n+1}: mean of v_2 {Fraction(sum(values), len(values))}, n(n-1)/24 = {Fraction(n*(n-1), 24)}")
    bad = nonzero = 0
    for _ in range(400):
        n = random.randint(2, 6)
        h = [random.random() for _ in range(2 * n + 1)]
        z = [((h[2 * k + 1] - h[0]) % 1, (h[2 * k + 2] - h[0]) % 1) for k in range(n)]
        v = casson(*petal_diagram(h))
        nonzero += v != 0
        bad += v != petals(z)
    print(f"petals: cyclic shift of the heights changes v_2 in {bad} of 400 ({nonzero} values nonzero)")
    loop_tests("petals", petals, lambda: (random.random(), random.random()),
               lambda z: (z, (z[1] + 1e-9, z[0] + 1e-9)),
               lambda z, i, j: interleave(*z[i], *z[j]), (400, 400, 200))

    bad = nonzero = 0
    for _ in range(300):
        p = rng.random((int(rng.integers(5, 10)), 3))
        v = casson_polygon(p)
        nonzero += v != 0
        bad += v != triangles([(p[k], p[(k + 1) % len(p)]) for k in range(len(p))])
    print(f"polygons: v_2 of the polygon and of its triangles differ in {bad} of 300 ({nonzero} values nonzero)")
    loop_tests("polygons", triangles, lambda: (rng.random(3), rng.random(3)), lambda z: (z, (z[1], z[0])),
               lambda z, i, j: linking(triangle(z[i], i), triangle(z[j], j)), (160, 400, 60))

    bad = nonzero = 0
    for _ in range(300):
        n = int(rng.integers(5, 10))
        X, Y = rng.random(n), rng.random(n)
        v = grid(X, Y)
        nonzero += v != 0
        bad += v != rectangles([(X[k], X[(k + 1) % n], Y[k]) for k in range(n)])
    print(f"grids: v_2 of the grid and of its rectangles differ in {bad} of 300 ({nonzero} values nonzero)")
    loop_tests("grids", rectangles, lambda: tuple(rng.random(3)), lambda z: (z, (z[1], z[0], z[2] + 1e-6)),
               lambda z, i, j: linking(rectangle(z[i], i), rectangle(z[j], j)), (160, 400, 60))

    def boundary(x, y, low, high):
        c = [(x, low, 0), (x, low, 1), (x, high, 1), (x, high, 0), (y, high, 0), (y, high, 1), (y, low, 1), (y, low, 0)]
        return np.array(c, float) + 1e-7 * rng.random((8, 3))
    bad = nonzero = 0
    for _ in range(3000):
        a, b = rng.random((2, 4))
        v = linking(boundary(*a), boundary(*b))
        nonzero += v != 0
        bad += v != -interleave(*a[:2], *b[:2]) * interleave(*a[2:], *b[2:])
    print(f"grids: lk of two rectangles differs from -I I in {bad} of 3000 ({nonzero} values nonzero)")

    bad = count = 0
    for c in range(3, 13):
        words = Counter()
        for w in itertools.product((1, -2), repeat=c - 2):
            d = two_bridge_diagram((1,) + w + (-2,))
            if d is not None:
                words[casson(*d)] += 1
        seqs = Counter(conway(b)[2] for b in even_sequences(c) if len(b) % 2 == 0)
        bad += words != seqs
        count += sum(words.values())
    print(f"two-bridge: laws of v_2 from words and from even fractions differ for {bad} of the "
          f"crossing numbers 3..12 ({count} words)")
    bad = 0
    for _ in range(300):
        b = [random.choice((-2, -1, 1, 2)) for _ in range(2 * random.randint(1, 4))]
        w = [(1 + i % 2) * (1 if x > 0 else -1) for i, x in enumerate(b) for _ in range(2 * abs(x))]
        bad += casson(*two_bridge_diagram(w)) != conway(b)[2]
    print(f"two-bridge: v_2 of the diagram of K[b] differs from the area in {bad} of 300")
    print("closures: v_2 of the closure of sigma_1^3 is", casson(*braid_diagram((1, 1, 1), 2)),
          "and of sigma_1 sigma_2^-1 sigma_1 sigma_2^-1 is", casson(*braid_diagram((1, -2, 1, -2), 3)))
    base_tests()


if __name__ == "__main__":
    with np.errstate(divide="ignore", invalid="ignore"):
        main()
