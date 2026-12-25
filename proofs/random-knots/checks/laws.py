"""Simulations against the limit laws of v_2, and the exact means."""
import cmath
import itertools
import multiprocessing
from fractions import Fraction
from math import factorial

import numpy as np
from scipy.integrate import quad
from scipy.special import gamma

from knots import braid_diagram, casson, conway, even_sequences


def two_bridge_phi(u):
    x = u / 3 ** .5
    return (np.cosh(x) - 1j / 3 ** .5 * np.sinh(x)) ** -.5


def two_bridge_density(x):
    return (3 ** .75 / (4 * np.pi ** 1.5) * np.exp(np.pi * x / (2 * 3 ** .5))
            * abs(gamma(.25 + .5j * 3 ** .5 * x)) ** 2)


def crossing_matrix(N):
    """n[a, b] = 1 if a chord a at height one crosses a chord b at height two."""
    pairs = list(itertools.combinations(range(N), 2))
    n = np.zeros((len(pairs),) * 2)
    for a, (i, j) in enumerate(pairs):
        for b, (p, q) in enumerate(pairs):
            x, y, z, w = (i, 0), (j, 0), (p, 1), (q, 1)
            n[a, b] = x < z < y < w or z < x < w < y
    return n


def braid_phi(N, u):
    n, k = crossing_matrix(N), 1 / (2 * N * (N - 1))
    S, R = (n + n.T) / 2, n - n.T

    def det(t):
        w, V = np.linalg.eigh(.5j * t * k * R)
        ratio = np.array([1 if abs(x) < 1e-12 else np.sinh(x) / x for x in w])
        return np.linalg.det((V * np.cosh(w)) @ V.conj().T
                             - 1j * t * k * S @ (V * ratio) @ V.conj().T)
    d = [det(t) for t in np.linspace(0, u, 400)]
    return abs(d[-1]) ** -.5 * cmath.exp(-.5j * np.unwrap(np.angle(d))[-1])


def braid_phi_3(u):
    x = u / (8 * 3 ** .5)
    return (1 - 1j * u / 6) ** -.5 / (np.cosh(x) - 1j / 3 ** .5 * np.sinh(x))


def random_two_bridge(c, rng):
    """Even fraction of a uniform two-bridge knot with c crossings, for even c.

    The sequence is uniform.  A knot is a sequence up to reversal, and for even c
    no sequence is a palindrome.  For odd c palindromes would need weight two.
    """
    assert c % 2 == 0
    while True:
        b, rest, last = [], c, 0
        while rest > 0:
            s = last if last and rng.random() < 2 / 3 else (-last or rng.choice((-1, 1)))
            k = int(rng.geometric(.75))
            rest -= 2 * k - (s == last)
            b.append(s * k)
            last = s
        if rest == 0 and len(b) % 2 == 0:
            return np.array(b)


def area(b):
    odd = np.where(np.arange(len(b)) % 2 == 0, b, 0)
    return int(np.cumsum(odd) @ (b - odd))


def random_braid(N, length, rng):
    while True:
        w = rng.integers(1, N, length) * rng.choice((-1, 1), length)
        d = braid_diagram(w.tolist(), N)
        if d is not None:
            return casson(*d)


def exact_sums(C, K):
    """For c <= C: number of two-bridge knots with c crossings and sums of a_0, a_2, ..., a_2K.

    A knot is an even sequence of even length up to reversal.  So its values
    are half the sum over all sequences plus half the sum over palindromes.
    """
    D = 2 * K + 2
    keys = [(s, p) for s in (1, -1) for p in (0, 1)]
    P = [{k: [0] * D for k in keys} for _ in range(C + 1)]
    Q = [{k: [0] * D for k in keys} for _ in range(C + 1)]
    n = [dict.fromkeys(keys, 0) for _ in range(C + 1)]
    for c in range(1, C + 1):
        for s in (1, -1):
            for k in range(1, c + 1):
                if 2 * k == c:
                    P[c][s, 1][1] += s * k
                    Q[c][s, 1][0] += 1
                    n[c][s, 1] += 1
                for s0, p in keys:
                    c0 = c - 2 * k + (s0 == s)
                    if c0 < 1:
                        continue
                    A, B, old, older = P[c][s, 1 - p], Q[c][s, 1 - p], P[c0][s0, p], Q[c0][s0, p]
                    n[c][s, 1 - p] += n[c0][s0, p]
                    for i in range(D):
                        A[i] += older[i] + (s * k * old[i - 1] if i else 0)
                        B[i] += old[i]
    all_sequences = [(n[c][1, 0] + n[c][-1, 0], [P[c][1, 0][2 * k] + P[c][-1, 0][2 * k] for k in range(K + 1)])
                     for c in range(C + 1)]
    return [(Fraction(a + b, 2), [Fraction(x + y, 2) for x, y in zip(s, t)])
            for (a, s), (b, t) in zip(all_sequences, palindrome_sums(C, K))]


def palindrome_sums(C, K):
    """The same sums over the palindromes b, rev(b), which have even length.

    If b has cost c0 (crossing number of the sequence), then b, rev(b) has
    cost 2 c0 - 1.  The matrix of rev(b) is the transpose of the matrix of b,
    so the Conway polynomial of b, rev(b) is p^2 + q^2, where (p, q) are the
    polynomials of b and of b without its last entry.
    """
    D = 2 * K + 2
    count, total = [0] * (C + 1), [[0] * (K + 1) for _ in range(C + 1)]
    state = {}  # (cost, last sign) -> number of b, sums of p^2, p q and q^2
    for c in range(1, (C + 1) // 2 + 1):
        for s in (1, -1):
            number, pp, pq, qq = 0, [0] * D, [0] * D, [0] * D
            for k in range(1, c + 1):
                x = s * k
                starts = [(1, [1] + [0] * (D - 1), [0] * D, [0] * D)] if 2 * k == c else []
                starts += [state[c0, s0] for s0 in (1, -1)
                           for c0 in [c - 2 * k + (s0 == s)] if (c0, s0) in state]
                for m, a, b, d in starts:  # new p = x z p + q, new q = p
                    number += m
                    for i in range(D):
                        pp[i] += (x * x * a[i - 2] if i > 1 else 0) + (2 * x * b[i - 1] if i else 0) + d[i]
                        pq[i] += (x * a[i - 1] if i else 0) + b[i]
                        qq[i] += a[i]
            state[c, s] = number, pp, pq, qq
            if 2 * c - 1 <= C:
                count[2 * c - 1] += number
                for k in range(K + 1):
                    total[2 * c - 1][k] += pp[2 * k] + qq[2 * k]
    return list(zip(count, total))


def sample(job):
    kind, size, count, seed = job
    rng = np.random.default_rng([2026, kind, seed])
    if kind == 2:
        return [area(random_two_bridge(size, rng)) / size for _ in range(count)]
    return [random_braid(kind, size, rng) / size for _ in range(count)]


def report(name, x, phi, us):
    x = np.asarray(x)
    print(f"{name}: {len(x)} knots, mean {x.mean():.4f}, variance {x.var():.4f}, positive {(x > 0).mean():.4f}")
    for u in us:
        z = np.exp(1j * u * x)
        print(f"   u={u}: simulation {z.mean():.3f}, limit {complex(phi(u)):.3f}, "
              f"standard errors {z.real.std() / len(x) ** .5:.4f}, {z.imag.std() / len(x) ** .5:.4f}")


def main():
    total, mean = (quad(lambda x: x ** k * two_bridge_density(x), -15, 25, limit=400)[0] for k in (0, 1))
    var = quad(lambda x: (x - mean) ** 2 * two_bridge_density(x), -15, 25, limit=400)[0]
    print(f"two-bridge density: mass {total:.8f}, mean {mean:.8f}, variance {var:.8f}, "
          f"P(X>0) = {quad(two_bridge_density, 0, 25, limit=400)[0]:.8f}")
    y = lambda x: 6 * np.exp(4 * np.pi * x / 3 ** .5) / np.cosh(4 * 3 ** .5 * np.pi * x)
    print(f"density of Y: mass {quad(y, -6, 6, points=[0], limit=400)[0]:.8f}, "
          f"mean {quad(lambda x: x * y(x), -6, 6, points=[0], limit=400)[0]:.8f} = 1/24")
    print("closed form for N=3 minus determinant:",
          max(abs(braid_phi_3(u) - braid_phi(3, u)) for u in (1, 3, 6, 12, 20)) < 1e-9 and "below 1e-9")
    print("means of the braid laws, N=2..6:", [float(np.trace(crossing_matrix(N))) / (4 * N * (N - 1)) for N in range(2, 7)])

    for c in range(3, 13):  # against a list of all knots
        knots = {min(b, b[::-1]): conway(b) for b in even_sequences(c) if len(b) % 2 == 0}
        listed = [sum(v[2 * k] for v in knots.values() if len(v) > 2 * k) for k in range(4)]
        assert exact_sums(c, 3)[c] == (len(knots), listed), c
    print("two-bridge: exact sums agree with a list of all knots for c = 3..12")
    sums = exact_sums(160, 3)
    for c in (5, 6, 39, 40, 159, 160):
        n, s = sums[c]
        cv = Fraction(c, 6) + Fraction(1, 36) - Fraction(9, 4) * (-1) ** c
        ratio = [float(s[k] / n / Fraction(c) ** k) * 6 ** k * factorial(k) for k in (1, 2, 3)]
        print(f"c={c}: mean of a_2 = {float(s[1] / n):.10f}, minus Cohen-Ville {float(s[1] / n - cv):.2e}; "
              f"6^k k! E a_2k / c^k = " + ", ".join(f"{r:.3f}" for r in ratio))

    runs = [("two-bridge c=2000", 2, 2000, 20000, two_bridge_phi, (1, 3)),
            ("closed 3-braids of length 300", 3, 300, 6000, lambda u: braid_phi(3, u), (6, 12)),
            ("closed 4-braids of length 301", 4, 301, 4000, lambda u: braid_phi(4, u), (6, 12))]
    parts = 20
    with multiprocessing.Pool() as pool:
        for name, kind, size, count, phi, us in runs:
            jobs = [(kind, size, count // parts, i) for i in range(parts)]
            report(name, sum(pool.map(sample, jobs, chunksize=1), []), phi, us)


if __name__ == "__main__":
    main()
