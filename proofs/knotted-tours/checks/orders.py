"""Stress the split-group cancellation, insertion coefficients and boundary margins."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product

from polygon import sgn, weight


def order(roles, sides):
    groups = [[] for _ in range(max(roles) + 1)]
    groups[roles[0]].append(0)
    for i, x in enumerate(sides, 1):
        row = groups[roles[i]]
        row.insert(len(row) if x else 0, i)
    return tuple(x for row in groups for x in row)


def mixed(m, r):
    """Sum signed multiplicities of actual transversal words, without assuming weights."""
    n = 0
    for roles in product(range(r), repeat=2 * m - 1):
        if len(set(roles)) == 1:
            continue
        total = defaultdict(int)
        # At stage j only the insertion bit from the group containing j can
        # affect the relative order. Enumerate both values even if they agree.
        for sides in product((0, 1), repeat=2 * m - 2):
            total[order(roles, sides)] += sgn(sides)
        assert not any(total.values())
        n += 1
    return n


def star(m):
    # Trace circles of smoothed diagrams directly, including all terms predicted to vanish.
    pairs = [(0, 2 * m - 1)] + [(j, j + 1) for j in range(1, 2 * m - 1, 2)]
    result = 0
    for sides in product((0, 1), repeat=2 * m - 2):
        word = order([0] * (2 * m - 1), sides) + (2 * m - 1,)
        matching = tuple(
            sorted(tuple(sorted((word.index(i), word.index(j)))) for i, j in pairs)
        )
        w = weight(matching)
        result += sgn(sides) * w
    assert result == (-1) ** m * 3 * 2 ** (2 * m - 3)
    return result


def margins():
    """Affine lower bounds increase for L >= 80000. Use 1/2 < log 2 < 7/10."""
    L = 80000
    log2hi = Q(7, 10)
    sparse = L * (Q(1, 20) - Q(1, 40) - Q(1, 5000)) - 1 - 4 * log2hi
    dense = L * (Q(1, 25) - Q(1, 40) - Q(1, 100) - Q(2, 5000)) - 2
    width = L * (Q(1, 200) - 24 * log2hi / 20000 - Q(1, 250)) - 3 * log2hi
    trials = L * (Q(21, 40) - Q(1, 3)) - (6 + 8 * 6) * log2hi
    assert min(sparse, dense, width, trials) > 0
    print(
        "Lower bounds on log margins, sparse, dense, width, trials:",
        sparse,
        dense,
        width,
        trials,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for m in range(2, 9):
        print("Star", m, star(m), flush=True)
    print(
        "Mixed assignments",
        sum(mixed(m, r) for m, r in ((2, 3), (3, 3), (4, 3), (5, 2))),
    )
    margins()
