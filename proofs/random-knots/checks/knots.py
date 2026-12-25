"""Diagrams of the random knots in the paper and their Casson invariant.

A diagram is a based sequence of passages (crossing id, passes over?) together
with the sign of every crossing.  The Casson invariant v_2 = a_2 is the
Polyak-Viro sum over pairs of crossings met in the order p q p q, where p is
first passed under and q is first passed over.
"""
import numpy as np


def casson(ids, over, sign):
    """v_2 from arrays: ids and over along the knot, sign per crossing."""
    ids, over, sign = np.asarray(ids), np.asarray(over, bool), np.asarray(sign, float)
    if len(ids) == 0:
        return 0
    order = np.argsort(ids, kind="stable")
    first, second = order[0::2], order[1::2]
    q = over[first]
    p1, p2, ep = first[~q], second[~q], sign[~q]
    q1, q2, eq = first[q], second[q], sign[q]
    hit = (p1[:, None] < q1) & (q1 < p2[:, None]) & (p2[:, None] < q2)
    return int(round(ep @ (hit @ eq)))


def polygon_diagram(points):
    """Diagram of the closed polygon through the points, projected along z."""
    P = np.asarray(points, float)
    n, d = len(P), np.roll(P, -1, 0) - P
    I, J = np.triu_indices(n, 2)
    keep = ~((I == 0) & (J == n - 1))
    I, J = I[keep], J[keep]
    r = P[J] - P[I]
    den = d[I, 0] * d[J, 1] - d[I, 1] * d[J, 0]
    s = (r[:, 0] * d[J, 1] - r[:, 1] * d[J, 0]) / den
    t = (r[:, 0] * d[I, 1] - r[:, 1] * d[I, 0]) / den
    ok = (s > 0) & (s < 1) & (t > 0) & (t < 1)
    I, J, s, t, den = I[ok], J[ok], s[ok], t[ok], den[ok]
    top = P[I, 2] + s * d[I, 2] > P[J, 2] + t * d[J, 2]
    k = np.arange(len(I))
    pos = np.concatenate([I + s, J + t])
    o = np.argsort(pos)
    return (np.concatenate([k, k])[o], np.concatenate([top, ~top])[o],
            np.sign(den) * np.where(top, 1, -1))


def petal_diagram(heights):
    """Star diagram of 2n+1 strands with the given heights (all distinct)."""
    h = np.asarray(heights, float)
    N = len(h)
    I, J = np.triu_indices(N, 2)
    keep = ~((I == 0) & (J == N - 1))
    I, J = I[keep], J[keep]

    def place(a, j):  # position of the crossing with strand j along strand a
        d = j - a
        return np.where(d % 2 == 0, -d / N, np.where(d > 0, 1 - d / N, -1 - d / N))

    k = np.arange(len(I))
    o = np.argsort(np.concatenate([I + .5 + .4 * place(I, J), J + .5 + .4 * place(J, I)]))
    top = h[I] > h[J]
    return (np.concatenate([k, k])[o], np.concatenate([top, ~top])[o],
            np.where((J - I) % 2 == 0, 1, -1) * np.where(top, 1, -1))


def braid_diagram(word, N):
    """Closure of a word of signed letters +-i; None if it is not a knot."""
    at = list(range(N))
    track = [[] for _ in range(N)]
    for t, s in enumerate(word):
        i = abs(s) - 1
        a, b = at[i], at[i + 1]
        track[a].append((t, s > 0))
        track[b].append((t, s < 0))
        at[i], at[i + 1] = b, a
    end = {s: p for p, s in enumerate(at)}
    seq, s, parts = [], 0, 0
    while True:
        seq += track[s]
        parts += 1
        s = end[s]
        if s == 0:
            break
    if parts < N:
        return None
    return [c for c, _ in seq], [o for _, o in seq], [1 if s > 0 else -1 for s in word]


def two_bridge_diagram(word):
    """The completion of Section 7 of a 3-braid word; None if not a knot.

    Caps join strands 2,3 and 1,4 at the start and strands 1,2 and 3,4 at the
    end.  Strand 4 is trivial.
    """
    at = [0, 1, 2]
    track = [[] for _ in range(4)]
    for t, s in enumerate(word):
        i = abs(s) - 1
        a, b = at[i], at[i + 1]
        track[a].append((t, s > 0))
        track[b].append((t, s < 0))
        at[i], at[i + 1] = b, a
    at.append(3)
    pos = {s: p for p, s in enumerate(at)}
    start_cap = {0: 3, 3: 0, 1: 2, 2: 1}
    end_cap = {0: 1, 1: 0, 2: 3, 3: 2}
    seq, down, s, parts = [], {}, 0, 0
    while True:
        seq += track[s]
        down[s] = True
        u = at[end_cap[pos[s]]]
        seq += track[u][::-1]
        down[u] = False
        parts += 2
        s = start_cap[u]
        if s == 0:
            break
    if parts < 4:
        return None
    where = {}
    for s in range(4):
        for t, _ in track[s]:
            where.setdefault(t, []).append(s)
    sign = [(1 if w > 0 else -1) * (1 if down[where[t][0]] == down[where[t][1]] else -1)
            for t, w in enumerate(word)]
    return [c for c, _ in seq], [o for _, o in seq], sign


def conway(b):
    """Coefficients of the Conway polynomial of K[b] by the recursion."""
    old, new = [0], [1]
    for x in b:
        nxt = [0] * (len(new) + 1)
        for i, a in enumerate(new):
            nxt[i + 1] += x * a
        for i, a in enumerate(old):
            nxt[i] += a
        old, new = new, nxt
    return new


def even_sequences(c):
    """Even continued fractions of all two-bridge links with c crossings."""
    def rec(rest, last):
        for s in (1, -1):
            k = 1
            while (cost := 2 * k - (last == s)) <= rest:
                if cost == rest:
                    yield (s * k,)
                else:
                    for tail in rec(rest - cost, s):
                        yield (s * k,) + tail
                k += 1
    return list(rec(c, 0))
