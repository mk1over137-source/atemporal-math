"""Geometric comparisons in the presence of several linking terms and two groups."""

from itertools import product

from polygon import (
    bracket,
    coeff,
    diagram,
    example,
    exercise,
    general,
    link,
    mixed_prediction,
    sgn,
    switch,
)


def regroup(b):
    # Star pairs (0,7), (1,2), (3,4), (5,6). Relabel as cross-group links.
    return tuple(b[i] for i in [0, 1, 3, 5, 4, 2, 7, 6])


def two_groups(b, mode):
    general(sum(b, ()))
    # Six independent vector differences. In each group there are three middle
    # roles and two end insertions. The two final blocks have a common role.
    table = {}
    histogram = {}
    for u in product((0, 1), repeat=2):
        order = []
        for g in range(2):
            seq = [3 * g]
            for j in (1, 2):
                side = u[j - 1] ^ (g if mode else 0)
                seq.insert(len(seq) if side else 0, 3 * g + j)
            order += seq
        order += [6, 7]
        delta = 0
        for v in product((0, 1), repeat=4):
            bits = [v[j % 3] ^ int(mode and j in (4, 5)) for j in range(6)] + [
                v[3],
                v[3] ^ 1,
            ]
            path = sum((switch(b[j], bits[j]) for j in order), ())
            ports, signs = diagram(path)
            val = coeff(bracket(ports, signs), 2)
            delta += sgn(v) * val
        # Predict the middle difference before inserting order differences.
        predicted = 0
        for roles in product((0, 1), repeat=4):
            active = [j + 3 * roles[j] for j in range(3)] + [6 + roles[3]]
            sign = (-1) ** (roles[3] + mode * (roles[1] + roles[2]))
            pick = tuple(b[i] for i in order if i in active)
            predicted += sign * mixed_prediction(pick, 2)
        assert delta == predicted, (delta, predicted)
        histogram[u] = delta
    for i, j in product((0, 1), repeat=2):
        x, y, z = b[3 * i : 3 * i + 3]
        w = b[6 + j]
        table[i, j] = 6 * (link(x, w) * link(y, z) - link(x, z) * link(y, w))
    # The two inversions in the second group's middle bits cancel. Its two
    # insertion bits may also both be reversed. Only the last role negates.
    expected = sum(table[i, 0] - table[i, 1] for i in range(2))
    observed = sum(sgn(u) * v for u, v in histogram.items())
    assert expected == observed, (expected, observed)
    return list(histogram.values()), observed


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    points = sorted(sum(example(2, 1731), ()))
    for rank in (
        (4, 6, 13, 15, 0, 7, 10, 12, 1, 2, 8, 14, 3, 5, 9, 11),
        (1, 2, 6, 13, 4, 8, 11, 12, 0, 3, 7, 9, 5, 10, 14, 15),
    ):
        b = tuple(tuple(points[i] for i in rank[j : j + 4]) for j in range(0, 16, 4))
        x, y, z, w = b
        h = link(x, w) * link(y, z)
        r = link(x, z) * link(y, w)
        counts, result = exercise(b)
        assert r * h and result == 6 * (h - r)
        print("Competing terms", h, r, counts, result, flush=True)
    b = example(4, 10431)
    for mode in (0, 1):
        print("Mixed groups", mode, two_groups(regroup(b), mode), flush=True)
        # 0–7, 1–2, 3–4, 5–6. Put the second group across its own final.
        diag = tuple(b[i] for i in [0, 1, 2, 5, 3, 4, 7, 6])
        diag = diag[:3] + (switch(diag[3], 0),) + diag[4:]
        print("Both groups contribute", mode, two_groups(diag, mode), flush=True)
