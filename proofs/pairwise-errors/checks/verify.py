"""Exact check of the certificates for three and four states. Python standard library only.

Usage: python3 -I verify.py            (both certificates, a few seconds)

X_1..X_N are self-adjoint unitaries without further relations. A word is a list of indices 0..N-1, equal
neighbours cancel, and the adjoint reverses a word. Numbers are a + b sqrt(r) with a, b rational, r = 3 for
N = 3 and r = 2 for N = 4. A block of a certificate has polynomials q_1..q_k and a symmetric matrix R.
Put p = sum of R_kl q_k^* q_l over all blocks and U = p - X_1 + X_2. The program checks
  (1) every R is positive definite, by exact elimination,
  (2) U is unchanged when X_1 and X_2 are exchanged, so U >= X_1 - X_2 and U >= X_2 - X_1,
  (3) U is unchanged by permutations of the other indices, so a copy U_ij is defined for every pair,
  (4) the sum of the U_ij is K + g (X_1 + ... + X_N), g = N-1-2/C, K = N(N-1)-2(N-2)/C, C = (1+sqrt(1-2/N))^2.
"""
import json
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path


def sign(a, b, r):
    """Sign of a + b sqrt(r)."""
    s = lambda x: (x > 0) - (x < 0)
    if s(a) == s(b) or b == 0:
        return s(a)
    if a == 0:
        return s(b)
    return s(a) * s(a * a - r * b * b)


def verify(path, n, r):
    mul = lambda x, y: (x[0] * y[0] + r * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    sub = lambda x, y: (x[0] - y[0], x[1] - y[1])

    def div(x, y):
        m = y[0] ** 2 - r * y[1] ** 2
        return mul(x, (y[0] / m, -y[1] / m))

    def word(u, v):
        out = list(u)
        for x in v:
            if out and out[-1] == x:
                out.pop()
            else:
                out.append(x)
        return tuple(out)

    p = {}
    for block in json.loads(path.read_text())["blocks"]:
        q = [[(tuple(w), (F(a), F(b))) for w, a, b in poly] for poly in block["q"]]
        low = [[(F(a), F(b)) for a, b in row] for row in block["R_lower"]]
        k = len(q)
        R = [[low[max(i, j)][min(i, j)] for j in range(k)] for i in range(k)]
        # expansion of the sum of squares
        for i in range(k):
            for j in range(k):
                for u, a in q[i]:
                    for v, b in q[j]:
                        w, c, old = word(u[::-1], v), mul(R[i][j], mul(a, b)), p.get(word(u[::-1], v), (0, 0))
                        p[w] = (old[0] + c[0], old[1] + c[1])
        # positive definiteness
        M = [row[:] for row in R]
        for i in range(k):
            if sign(*M[i][i], r) <= 0:
                return f"block of size {k} is not positive definite"
            for a in range(i + 1, k):
                f = div(M[a][i], M[i][i])
                for b in range(i, k):
                    M[a][b] = sub(M[a][b], mul(f, M[i][b]))
        print(f"  block of size {k}: positive definite, words of length at most {max(len(w) for x in q for w, _ in x)}")
    U = dict(p)
    U[(0,)] = sub(U.get((0,), (0, 0)), (1, 0))
    U[(1,)] = sub(U.get((1,), (0, 0)), (-1, 0))
    clean = lambda P: {w: c for w, c in P.items() if c != (0, 0)}
    U = clean(U)
    relabel = lambda s: {tuple(s[x] for x in w): c for w, c in U.items()}
    for s in permutations(range(n)):
        if {s[0], s[1]} == {0, 1} and relabel(s) != U:
            return f"not invariant under {s}"
    total = {}
    for i, j in combinations(range(n), 2):
        s = (i, j) + tuple(x for x in range(n) if x not in (i, j))
        for w, c in relabel(s).items():
            old = total.get(w, (0, 0))
            total[w] = (old[0] + c[0], old[1] + c[1])
    # 1/C = (N/2)^2 (1 - sqrt(1-2/N))^2 and sqrt(1-2/N) = sqrt(3)/3 or sqrt(2)/2
    root = (F(0), F(1, 3) if n == 3 else F(1, 2))
    assert mul(root, root) == (1 - F(2, n), 0)
    h = (1 - root[0], -root[1])
    inv = tuple(F(n * n, 4) * x for x in mul(h, h))
    g = (n - 1 - 2 * inv[0], -2 * inv[1])
    K = (n * (n - 1) - 2 * (n - 2) * inv[0], -2 * (n - 2) * inv[1])
    target = {(): K, **{(i,): g for i in range(n)}}
    if clean(total) != target:
        return "wrong sum over the pairs"
    print(f"  U has {len(U)} words, sum over the pairs = {K[0]} + {K[1]} sqrt({r}) + ({g[0]} + {g[1]} sqrt({r})) (X_1 + ... + X_{n})")
    return "valid"


here = Path(__file__).resolve().parent
for n, r in ((3, 3), (4, 2)):
    print(f"N = {n}")
    result = verify(here / f"certificate{n}.json", n, r)
    print(" ", result)
    if result != "valid":
        raise SystemExit(1)
