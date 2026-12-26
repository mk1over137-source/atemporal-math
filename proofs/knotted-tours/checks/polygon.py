"""Exact polygonal tests for the exchange and Jones identities, using Python 3.11+."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def sub(p, q):
    return tuple(a - b for a, b in zip(p, q))


def det(x, y, z):
    return (
        x[0] * (y[1] * z[2] - y[2] * z[1])
        - x[1] * (y[0] * z[2] - y[2] * z[0])
        + x[2] * (y[0] * z[1] - y[1] * z[0])
    )


def hit(tri, p, q):
    """Oriented intersection of segment pq with the interior of the triangle."""
    a, b, c = tri
    u, v, d, w = sub(b, a), sub(c, a), sub(q, p), sub(p, a)
    D = det(u, v, d)
    s = 1 if D > 0 else -1
    if D == 0:
        assert det(u, v, w)
        return 0
    i, j, k = s * det(w, v, d), s * det(u, w, d), -s * det(u, v, w)
    return s if i > 0 and j > 0 and i + j < abs(D) and 0 < k < abs(D) else 0


def cycle(t):
    return zip(t, t[1:] + t[:1])


def delta_edges(b):
    a, x, y, d = b
    return ((a, x), (x, y), (y, d), (y, a), (x, y), (d, x))


def link(b, c):
    """Bound the first difference by two oriented flat triangles."""
    return sum(hit(t, p, q) for t in (b[:3], b[1:]) for p, q in delta_edges(c))


def cross2(a, b):
    return a[0] * b[1] - a[1] * b[0]


@cache
def crossing(p, q, r, s):
    u, v, w = sub(q, p), sub(s, r), sub(r, p)
    a, b, d = cross2(w, v), cross2(w, u), cross2(u, v)
    if d < 0:
        a, b, d = -a, -b, -d
    if not (0 < a < d and 0 < b < d):
        return None
    h = (p[2] - r[2]) * d + a * u[2] - b * v[2]
    assert h
    sign = 1 if h * cross2(u, v) > 0 else -1
    return (Fraction(a, d), Fraction(b, d), sign, Fraction(p[0] * d + a * u[0], d))


def diagram(t):
    """Oriented projection with exact rational intersection parameters."""
    edges = tuple(cycle(t))
    events = []
    for i, j in combinations(range(len(t)), 2):
        if j == i + 1 or (i == 0 and j == len(t) - 1):
            continue
        pt = crossing(*edges[i], *edges[j])
        if pt is not None:
            a, b, sign, x = pt
            events.append((x, i, a, j, b, sign))
    events.sort()
    ports = []
    for k, (_, i, a, j, b, _) in enumerate(events):
        ports.extend([(i, a, 4 * k), (j, b, 4 * k + 2)])
    assert len({(i, a) for i, a, _ in ports}) == len(ports)
    return tuple(j for *_, j in sorted(ports)), tuple(v[-1] for v in events)


def bracket(ports, signs):
    """Kauffman bracket with writhe correction. Return the full Laurent polynomial in t."""
    if not ports:
        return {0: 1}
    edges = [0] * (2 * len(ports))
    for a, b in cycle(ports):
        edges[a + 1] = b
        edges[b] = a + 1
    dp = {tuple(edges): {0: 1}}
    for k, s in enumerate(signs):
        out = defaultdict(lambda: defaultdict(int))
        for state, f in dp.items():
            for shift, pairs in ((s, ((0, 3), (1, 2))), (-s, ((0, 2), (1, 3)))):
                # Resolve a crossing. Each extra closed component gives -A^2-A^-2.
                e = list(state)
                circles = 0
                for i, j in pairs:
                    a, b = e[i], e[j]
                    if a == j:
                        circles += 1
                    else:
                        e[a] = b
                        e[b] = a
                circles -= int(k == len(signs) - 1)
                assert circles >= 0
                g = out[tuple(v - 4 for v in e[4:])]
                for power, c in f.items():
                    if c:
                        for i in range(circles + 1):
                            g[power + shift + 2 * circles - 4 * i] += (
                                c * (-1) ** circles * comb(circles, i)
                            )
        dp = out
    w = sum(signs)
    answer = {}
    for p, c in dp[()].items():
        if c:
            assert (3 * w - p) % 4 == 0
            answer[(3 * w - p) // 4] = c * (-1 if w % 2 else 1)
    assert sum(answer.values()) == 1
    assert sum(i * v for i, v in answer.items()) == 0
    return answer


def coeff(f, m):
    return sum(
        v * (comb(i, m) if i >= 0 else (-1) ** m * comb(m - i - 1, m))
        for i, v in f.items()
    )


def partnerings(labels):
    if not labels:
        yield ()
        return
    i = labels[0]
    for j in labels[1:]:
        for p in partnerings(tuple(x for x in labels[1:] if x != j)):
            yield ((i, j),) + p


@cache
def weight(p):
    # Follow the oriented successor at each smoothed preimage.
    n = 2 * len(p)
    ans = 0
    for bits in product((0, 1), repeat=len(p)):
        nxt = [(i + 1) % n for i in range(n)]
        for b, (i, j) in zip(bits, p):
            if b:
                nxt[i], nxt[j] = nxt[j], nxt[i]
        loops = 0
        for k in range(n):
            if nxt[k] != -1:
                loops += 1
                while nxt[k] != -1:
                    nxt[k], k = -1, nxt[k]
        ans += 2 ** (len(p) - sum(bits)) * (-2) ** (loops - 1)
    return ans


def mixed_prediction(blocks, m):
    if len(blocks) > 2 * m:
        return 0
    assert len(blocks) == 2 * m
    links = {
        (i, j): link(blocks[i], blocks[j]) for i, j in combinations(range(2 * m), 2)
    }
    ans = 0
    for p in partnerings(tuple(range(2 * m))):
        term = weight(p)
        for i, j in p:
            term *= links[i, j]
        ans += term
    return ans


def switch(b, x):
    return b if x else (b[0], b[2], b[1], b[3])


def insert(blocks, bits):
    order = [0]
    for i, x in enumerate(bits, 1):
        order.insert(len(order) if x else 0, i)
    return tuple(blocks[i] for i in order) + (blocks[-1],)


def sgn(bits):
    return (-1) ** bits.count(0)


# Fix the abscissas used in the audit across Python versions. Each row was
# sorted(Random(seed).sample(range(1, 100000), 8*m)) on Python 3.15.3.
ABSCISSAS = {
    (2, 1731): (
        7940,
        14791,
        14875,
        25219,
        28226,
        52973,
        61315,
        62840,
        63197,
        73793,
        78976,
        79330,
        84009,
        95014,
        95045,
        96228,
    ),
    (3, 1731): (
        2404,
        7940,
        14791,
        14875,
        22095,
        25219,
        28226,
        28999,
        37123,
        52973,
        61315,
        62840,
        63197,
        65532,
        68427,
        73793,
        73872,
        78976,
        79330,
        84009,
        93495,
        95014,
        95045,
        96228,
    ),
    (4, 8231): (
        3527,
        6468,
        6735,
        12752,
        16745,
        20873,
        25040,
        34797,
        35152,
        35986,
        39497,
        43427,
        49525,
        49935,
        51738,
        57507,
        67030,
        67528,
        69787,
        71778,
        74054,
        84844,
        85742,
        86023,
        87824,
        88171,
        88787,
        89451,
        90393,
        93828,
        97195,
        99542,
    ),
    (4, 10431): (
        2079,
        2548,
        3220,
        3384,
        3546,
        3703,
        5836,
        6990,
        14311,
        14356,
        21875,
        25697,
        30227,
        31226,
        34175,
        34387,
        40139,
        47020,
        48493,
        49176,
        50109,
        52739,
        55373,
        75370,
        77950,
        79030,
        79636,
        80854,
        82540,
        83113,
        93668,
        99625,
    ),
}


def example(m, seed, reflect=False):
    points = tuple(
        (i, i * i, (-1 if reflect else 1) * i**3) for i in ABSCISSAS[m, seed]
    )
    out = [None] * (2 * m)
    for r, (i, j) in enumerate(
        [(0, 2 * m - 1)] + [(2 * k - 1, 2 * k) for k in range(1, m)]
    ):
        cloud = points[8 * r : 8 * r + 8]
        for ix in permutations(range(8)):
            b, c = tuple(cloud[a] for a in ix[:4]), tuple(cloud[a] for a in ix[4:])
            if abs(link(b, c)) == 1:
                out[i], out[j] = b, c
                break
    return tuple(out)


def general(points):
    for a, b, c in combinations(points, 3):
        assert cross2(sub(b, a), sub(c, a)) != 0
    for a, b, c, d in combinations(points, 4):
        assert det(sub(b, a), sub(c, a), sub(d, a)) != 0


def exercise(blocks, orders=None):
    m = len(blocks) // 2
    general(sum(blocks, ()))
    for b, c in combinations(blocks, 2):
        crossing_sum = sum(
            z[2]
            for e in delta_edges(b)
            for f in delta_edges(c)
            if (z := crossing(*e, *f)) is not None
        )
        assert 2 * link(b, c) == 2 * link(c, b) == crossing_sum
    star = link(blocks[0], blocks[-1])
    for i in range(1, 2 * m - 1, 2):
        star *= link(blocks[i], blocks[i + 1])
    total = 0
    # Tours, non-unit Jones polynomials, maximum crossings, nonzero middle differences.
    counts = [0, 0, 0, 0]
    all_orders = orders is None
    if all_orders:
        orders = product((0, 1), repeat=2 * m - 2)
    for choices in orders:
        ordered = insert(blocks, choices)
        expected = mixed_prediction(ordered, m)
        diffs = [0] * (m + 1)
        for bits in product((0, 1), repeat=2 * m):
            tour = sum((switch(b, x) for b, x in zip(ordered, bits)), ())
            p, s = diagram(tour)
            v = bracket(p, s)
            counts[0] += 1
            counts[1] += int(v != {0: 1})
            counts[2] = max(counts[2], len(s))
            for j in range(2, m + 1):
                diffs[j] += sgn(bits) * coeff(v, j)
        assert diffs[m] == expected and all(x == 0 for x in diffs[:m]), (
            choices,
            diffs,
            expected,
        )
        counts[3] += int(expected != 0)
        total += sgn(choices) * diffs[m]
    if all_orders and all(
        not link(blocks[i], blocks[j])
        for i, j in combinations(range(2 * m), 2)
        if (i, j) != (0, 2 * m - 1) and not (i % 2 == 1 and j == i + 1)
    ):
        assert total == (-1) ** m * 3 * 2 ** (2 * m - 3) * star, (total, star)
    return counts, total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for m in (2, 3):
        for mirror in (False, True):
            b = example(m, 1731, mirror)
            print(m, "mirror" if mirror else "original", exercise(b), flush=True)
    print(4, "original", exercise(example(4, 8231)), flush=True)
