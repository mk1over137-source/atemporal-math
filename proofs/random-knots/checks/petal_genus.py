"""Checks for the bound 2 g_4(K) >= |w(pi)| - n on knots with 2n + 1 petals.

1. The signs in the formula for w agree with the crossing signs of the star diagram in
   knots.py, in which consecutive strands do not cross, and w does not change when the
   heights or the strands are rotated.
2. All petal diagrams with 3, 5, 7 and 9 petals: a diagram that reduces to one strand
   by removing two consecutive strands with neighbouring heights is an unknot, so the
   bound requires |w| <= n for it.  The largest |w| is n^2.
3. A permutation with |w| = n^2 has the Casson invariant of the torus knot of type
   (n, n + 1), for which the bound is an equality.
4. Monte Carlo values for the limit W of w/n and for random permutations.
"""
import itertools
from functools import lru_cache

import numpy as np

from knots import casson, petal_diagram


def writhe(p, star=False):
    """w(pi); with star=True only the pairs of strands that cross in the star diagram."""
    N, w = len(p), 0
    for i in range(N):
        for j in range(i + 1, N):
            if star and (j == i + 1 or (i == 0 and j == N - 1)):
                continue
            s = 1 if p[j] > p[i] else -1
            w += s if (j - i) % 2 == 0 else -s
    return w


@lru_cache(maxsize=None)
def reduces(p):
    """True if removing pairs of consecutive strands with neighbouring heights ends at one strand."""
    N = len(p)
    if N <= 1:
        return True
    for i in range(N):
        j = (i + 1) % N
        if (p[i] - p[j]) % N in (1, N - 1):
            rest = [x for k, x in enumerate(p) if k not in (i, j)]
            rank = {x: r for r, x in enumerate(sorted(rest))}
            if reduces(tuple(rank[x] for x in rest)):
                return True
    return False


rng = np.random.default_rng(7)

# 1
for _ in range(300):
    N = int(rng.choice([5, 7, 9, 11, 13, 21]))
    p = [int(x) for x in rng.permutation(N)]
    w = writhe(p)
    sign = petal_diagram(p)[2]
    assert int(round(float(np.sum(sign)))) == -writhe(p, star=True)
    k = int(rng.integers(N))
    assert writhe([(x + k) % N for x in p]) == w and writhe(p[k:] + p[:k]) == w
print("1. the crossing signs of the star diagram are those of the formula with the opposite sign, and w is invariant under rotations")

# 2
best = {}
for N in (3, 5, 7, 9):
    n, top, unknots, bad, total = (N - 1) // 2, 0, 0, 0, 0
    for p in itertools.permutations(range(N)):
        if p[0] != 0:
            break
        w = writhe(p)
        total += 1
        if abs(w) > top:
            top, best[N] = abs(w), p
        if reduces(p):
            unknots += 1
            bad += abs(w) > n
    assert bad == 0 and top == n * n
    print(f"2. {N} petals: {total} diagrams up to rotation of heights, {unknots} reduce to one strand, "
          f"all of these have |w| <= {n}; largest |w| = {top} = n^2")

# 3
for N, p in best.items():
    n = (N - 1) // 2
    torus = (n * n - 1) * ((n + 1) ** 2 - 1) // 24
    assert abs(casson(*petal_diagram(list(p)))) == torus
    print(f"3. {N} petals: heights {p} have |w| = {n * n} and |v_2| = {torus}, as the torus knot ({n}, {n + 1})")

# 4
M, K = 400000, 400
W = np.zeros(M)
for k in range(1, K + 1):
    W += np.log(np.tan(np.pi * rng.random(M) / 2)) / k
W *= 4 / np.pi ** 2
print(f"4. limit W: variance {W.var():.4f} (exact 2/3), P(|W| > 1) = {(abs(W) > 1).mean():.4f}, "
      f"E(|W| - 1)^+ / 2 = {np.maximum(abs(W) - 1, 0).mean() / 2:.4f}")
for n, reps in ((25, 4000), (100, 4000), (400, 1500)):
    N = 2 * n + 1
    alt = np.where((np.arange(N)[None, :] - np.arange(N)[:, None]) % 2 == 0, 1, -1)
    iu = np.triu_indices(N, 1)
    w = np.empty(reps)
    for r in range(reps):
        p = rng.permutation(N)
        w[r] = (np.sign(p[None, :] - p[:, None]) * alt)[iu].sum()
    b = np.maximum(abs(w) - n, 0) / 2
    print(f"   n = {n}: var(w/n) = {(w / n).var():.4f}, P(|w| > n) = {(abs(w) > n).mean():.4f}, "
          f"mean of the bound / n = {b.mean() / n:.4f}")
