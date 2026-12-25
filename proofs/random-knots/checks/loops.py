"""Closed loops attached to a base curve, for the three models of Section 3.

A loop is given by its random variables: (X, Y) for petals, (x, x') for the
triangle o x x' and (x, x', y) for the rectangle [x, x'] x [0, y] of a grid.
The functions petals, triangles and rectangles return the Casson invariant of
the base curve with the given loops, in this order.
"""
import itertools

import numpy as np

from knots import casson, petal_diagram, polygon_diagram

BASE = np.array([.41, .53, .47])       # the point o
ALONG = np.array([.61, .37, .29])      # direction of the segment I
ASIDE = np.array([-.2, .55, .71])      # side on which the base curve returns
SHORT, TINY = 1e-4, 1e-8


def casson_polygon(points):
    points = np.asarray(points, float)
    return casson(*polygon_diagram(points)) if len(points) > 3 else 0


def petals(loops):
    return casson(*petal_diagram([-1.0] + [h for z in loops for h in z])) if len(loops) > 1 else 0


def triangle(z, k):
    """The k-th triangle; the k-th loop is shifted a little."""
    shift = TINY * k * ASIDE[::-1]
    return [BASE + SHORT * k * ALONG, z[0] + shift, z[1] + shift, BASE + SHORT * (k + .5) * ALONG]


def triangles(loops):
    points = [p for k, z in enumerate(loops) for p in triangle(z, k)]
    return casson_polygon(points + [BASE + SHORT / 2 * len(loops) * ALONG + SHORT ** 2 * ASIDE])


def rectangle(z, k):
    """The k-th rectangle with its two tails; vertical segments lie above."""
    a, b, y = z[0] + SHORT * k, z[1] + SHORT * (k + .5), z[2]
    low, high = SHORT * k - .5, SHORT * (k + .5) - .5
    corners = [(-1, low, 0), (a, low, 0), (a, low, 1), (a, y, 1), (a, y, 0),
               (b, y, 0), (b, y, 1), (b, high, 1), (b, high, 0), (-1, high, 0)]
    tilt = np.random.default_rng(k).random((10, 3))
    return list(np.array(corners, float) + TINY * tilt)


def rectangles(loops):
    points = [p for k, z in enumerate(loops) for p in rectangle(z, k)]
    return casson_polygon(points + [np.array([-1.3, SHORT * len(loops) / 2 - .5, .3])])


def grid(X, Y):
    """The knot of a grid diagram with vertical segments above."""
    n, points = len(X), []
    for k in range(n):
        x, y = X[(k + 1) % n], Y[(k + 1) % n]
        points += [(X[k], Y[k], 0), (x, Y[k], 0), (x, Y[k], 1), (x, y, 1)]
    tilt = np.random.default_rng(0).random((4 * n, 3))
    return casson_polygon(np.array(points, float) + 1e-7 * tilt)


def alternating(value, loops):
    """Phi(c_S): the alternating sum of v_2 over the subsets of the loops."""
    s = len(loops)
    return sum((-1) ** (s - k) * value([loops[i] for i in t])
               for k in range(s + 1) for t in itertools.combinations(range(s), k))


def linking(P, Q):
    """Linking number of two closed polygons from their projection."""
    P, Q = np.asarray(P, float), np.asarray(Q, float)
    d, e = np.roll(P, -1, 0) - P, np.roll(Q, -1, 0) - Q
    r = Q[None] - P[:, None]
    den = d[:, None, 0] * e[None, :, 1] - d[:, None, 1] * e[None, :, 0]
    s = (r[..., 0] * e[None, :, 1] - r[..., 1] * e[None, :, 0]) / den
    t = (r[..., 0] * d[:, None, 1] - r[..., 1] * d[:, None, 0]) / den
    hit = (0 < s) & (s < 1) & (0 < t) & (t < 1)
    above = P[:, None, 2] + s * d[:, None, 2] > Q[None, :, 2] + t * e[None, :, 2]
    total = int((np.sign(den) * np.where(above, 1, -1))[hit].sum())
    assert total % 2 == 0
    return total // 2
