"""Recomputes the first values, the decimal constants and the thresholds printed in the paper.

The other tables and fits are recomputed by explicit_bounds.py, airy_exact.py and petal_values.py.
Run: python3 -IB check_numbers.py        (about 15 seconds; needs mpmath)
"""
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import permutations
from math import comb, exp, factorial, lgamma, log, prod

from mpmath import airyai, airyaizero, mp, mpf, nstr, quad

mp.dps = 30


# ---------------------------------------------------------------- Theorem 1 and the table of first values
def mul(a, b, N):
    c = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:N + 1 - i]):
                c[i + j] += x * y
    return c


def recurrence(M):
    """F_1, F_3, ..., F_M from the formula of Theorem 1 as printed."""
    F = {1: 1}
    for N in range(3, M + 1, 2):
        geo = [1 - i % 2 for i in range(N + 1)]
        phi, psi = mul([0, 1, 0, 1], geo, N), mul([0, 0, 2], geo, N)
        P, Q = [[1] + [0] * N], [[1] + [0] * N]
        for _ in range(N):
            P.append(mul(P[-1], phi, N))
            Q.append(mul(Q[-1], psi, N))
        rest = Fr(0)
        for t in range(1, N + 1):
            for s in range(1, t + 1, 2):
                c = Fr((-1) ** (N - t) * N * N, t * t) * comb(t, s) * (factorial(t) // factorial(s)) * mul(P[s], Q[t - s], N)[N]
                if s == N:
                    assert c == 1
                else:
                    rest += c * F[s]
        F[N] = int(2 * N - rest)
        assert F[N] == 2 * N - rest
    return F


F = recurrence(13)
assert list(F.values()) == [1, 6, 110, 3934, 223470, 17896406, 1871944750]
print("F_N from the recurrence:", F)


def available(word, cyclic):
    m = len(word)
    for i in range(m if cyclic else m - 1):
        d = word[i] - word[(i + 1) % m]
        if (d % m in (1, m - 1)) if cyclic else abs(d) == 1:
            yield i, (i + 1) % m


def delete(word, pair):
    rest = [h for i, h in enumerate(word) if i not in pair]
    rank = {h: r for r, h in enumerate(sorted(rest))}
    return tuple(rank[h] for h in rest)


@lru_cache(None)
def reducible(word, cyclic):
    if len(word) == (1 if cyclic else 0):
        return True
    return any(reducible(delete(word, pair), cyclic) for pair in available(word, cyclic))


for N in (3, 5, 7, 9):                    # rotations preserve reducibility: the largest height is last
    assert N * sum(reducible(p + (N - 1,), True) for p in permutations(range(N - 1))) == F[N]


def grow(words, cyclic):
    """All words that one deletion takes to one of the given reducible words; cyclic words end with their maximum."""
    new = set()
    for w in words:
        m = len(w) + 2
        for h in range(m if cyclic else m - 1):
            low, high = min(h, (h + 1) % m), max(h, (h + 1) % m)
            up = [x + (x >= low) for x in w]
            up = [x + (x >= high) for x in up]
            for i in range(len(w) if cyclic else m - 1):
                for pair in ([low, high], [high, low]):
                    u = up[:i] + pair + up[i:]
                    if cyclic:
                        k = u.index(m - 1) + 1
                        u = u[k:] + u[:k]
                    new.add(bytes(u))
    return new


words, L = {b""}, []
for n in range(1, 6):
    words = grow(words, False)
    L.append(len(words))
    if n < 5:
        assert L[-1] == sum(reducible(p, False) for p in permutations(range(2 * n)))
assert L == [2, 22, 546, 22878, 1399618]
print("L_1, ..., L_5 by exhaustive enumeration:", L)
words = {b"\0"}
for N in (3, 5, 7, 9, 11):
    words = grow(words, True)
    assert N * len(words) == F[N]
assert len(words) == 1626946
del words
print("F_N by exhaustive enumeration for N <= 11;", F[11] // 11, "words with eleven petals and the largest height last")

U = [1]
for n in range(1, 801):                   # Horner scheme for the factors j!
    total, c = 0, 1
    for j in range(n, 0, -1):
        total = j * (c * c * U[n - j] - total)
        c = c * (j * (2 * n - j + 1)) // ((2 * n - 2 * j + 2) * (2 * n - 2 * j + 1))
    U.append(total)
A = [u << n for n, u in enumerate(U)]
assert U[:7] == [1, 1, 7, 109, 2767, 99385, 4662859]
assert A[1:7] == [2, 28, 872, 44272, 3180320, 298422976]
print("U_0, ..., U_6:", U[:7], "  A_1(1), ..., A_6(1):", A[1:7])
closed = [(2 * n + 1) * 4**n * factorial(n) * comb(3 * n, n) for n in range(801)]
assert closed[1:7] == [36, 2400, 225792, 27371520, 4059095040, 711717027840]
print("N 4^n n! binom(3n,n), n = 1, ..., 6:", closed[1:7])
quotients = ["%.4f" % (F[N] / factorial(N)) for N in range(3, 14, 2)]
assert quotients == ["1.0000", "0.9167", "0.7806", "0.6158", "0.4483", "0.3006"]
print("F_N/N!:", quotients)

# ---------------------------------------------------------------- examples in the text
assert delete((0, 2, 1, 4, 3), (1, 2)) == (0, 2, 1) and reducible((0, 2, 1, 4, 3), True)
assert not list(available((0, 2, 4, 1, 3), True))
assert F[7] // 7 == 562 and F[9] // 9 == 24830 and 24992 - F[9] // 9 == 162
print("13254 is cancellable, 13524 has no available pair, 24992 - F_9/9 = 162")


# ---------------------------------------------------------------- matched words, layers and stages for n <= 4
def matchings(entries):
    """Successful matchings, as sets of pairs of (position, height)."""
    if not entries:
        return {frozenset()}
    order = sorted(h for _, h in entries)
    found = set()
    for a, b in zip(entries, entries[1:]):
        if abs(order.index(a[1]) - order.index(b[1])) == 1:
            for m in matchings(tuple(e for e in entries if e not in (a, b))):
                found.add(m | {(a, b)})
    return found


def stages(matching):
    """The stage of every pair: the longest chain x_1, ..., x_i with x_(j+1) inside x_j in S_j."""
    def inside(x, y, axis):               # x strictly inside y; axis 1 is the height order
        lo, hi = sorted(e[axis] for e in y)
        return all(lo < e[axis] < hi for e in x)
    level, stage, i = set(matching), {}, 1
    while level:
        for x in level:
            stage[x] = i
        level = {x for x in matching for y in level if x != y and inside(x, y, i % 2)}
        i += 1
    return stage


def b(p, k):
    return p * comb(p + 2 * k, k) // (p + 2 * k)


for n in range(1, 5):
    count, forced = {}, 0
    for w in permutations(range(2 * n)):
        v, ok = w, True                   # the class C: at every round all available pairs are disjoint
        while v and ok:
            pairs = list(available(v, False))
            used = [i for pair in pairs for i in pair]
            ok = bool(pairs) and len(set(used)) == len(used)
            v = delete(v, set(used))
        forced += ok
        if reducible(w, False):
            for m in matchings(tuple(enumerate(w))):
                s = list(stages(m).values())
                key = tuple(s.count(i) for i in range(1, max(s) + 1))
                count[key] = count.get(key, 0) + 1
    assert forced == [2, 16, 404, 16238][n - 1] and sum(count.values()) == A[n]
    assert len(count) == 2 ** (n - 1)
    for ks, c in count.items():
        m = [sum(ks[:i]) for i in range(n + 1)]
        assert c == 2**n * prod(b(k0, k) * factorial(2 * m[i] + k) // factorial(2 * m[i])
                                for i, (k0, k) in enumerate(zip((1,) + ks, ks)))
print("matched words with n <= 4 pairs, sorted by their stages, agree with every term of the stage sum;",
      "the class C has 2, 16, 404, 16238 elements")
example = ((0, 3), (1, 7), (2, 1), (3, 2), (4, 4), (5, 8), (6, 6), (7, 5))
drawn = {(3, 8): 1, (4, 7): 2, (5, 6): 2, (1, 2): 3}
pairs = {tuple(sorted(e[1] for e in x)): s for m in matchings(example) for x, s in stages(m).items()
         if {tuple(sorted(e[1] for e in y)) for y in m} == set(drawn)}
assert pairs == drawn
two = [len([1 for x, y in m if abs(x[0] - y[0]) == 1]) for m in matchings(tuple((i, i + 1) for i in range(4)))]
assert sorted(two) == [1, 2]
print("the stages in the figure are correct; 1234 has two successful matchings, with one and two exposed pairs")

# ---------------------------------------------------------------- layers and stage sum for n <= 40
layer = {(0, 0): 1}
for n in range(1, 41):
    for d in range(1, n + 1):
        r = n - d
        layer[n, d] = 2**d * factorial(d) * sum(
            layer.get((r, k), 0) * sum((-1) ** i * comb(k, i) * comb(2 * r - i + d, d) ** 2 for i in range(k + 1))
            for k in range(r + 1))
    row = [layer.get((n, d), 0) for d in range(n + 1)]
    assert sum(row) == A[n] and A[n] * (2 * n + 1) ** 2 <= closed[n]
    for j in range(n + 1):
        assert sum(comb(d, j) * row[d] for d in range(n + 1)) == 2**j * factorial(j) * comb(2 * n - j, j) ** 2 * A[n - j]


@lru_cache(None)
def stage_sum(m, p, rest):
    if rest == 0:
        return 1
    return sum(b(p, k) * 2**k * prod(range(2 * m + 1, 2 * m + k + 1)) * stage_sum(m + k, k, rest - k)
               for k in range(1, rest + 1))


assert all(stage_sum(0, 1, n) == A[n] for n in range(1, 41))
print("layer recurrence, second count, stage sum and the bound of the growth rate section agree for n <= 40")


# ---------------------------------------------------------------- comparison of the bounds
def gain(n):                              # log of (bound of Theorem 2)/(closed upper bound for F_N of Theorem 4)
    thm2 = log(2 * n + 1) + n * log(4) + lgamma(3 * n + 1) - lgamma(2 * n + 1) - n * log(27) - lgamma(n + 1)
    return thm2 - (log(3) + 6 + 2 * log(2 * n + 1) - 2 * n ** (1 / 3))


signs = [gain(n) > 0 for n in range(1, 20001)]
assert not any(signs[:794]) and all(signs[794:])
for n in range(14, 20000):                # the quotient of the bounds decreases by at least the factor given in the text
    assert gain(n + 1) - gain(n) > 2 / 3 * (n + 1) ** (-2 / 3) - 3 / (2 * n) > 0
assert all((2 * n + 1) ** 2 * A[n] <= closed[n] for n in range(801))
assert gain(10**4) > 20 and gain(10**6) > 170
print("the closed bound of Theorem 4 is smaller than that of Theorem 2 exactly for n >= 795 (tested to 20000, the quotient decreases from n = 14 on);",
      "gains at 10^4 and 10^6: e^%.2f, e^%.2f" % (gain(10**4), gain(10**6)))
print("N^2 A_n(1) is at most the bound of Theorem 2 for n <= 800")

# ---------------------------------------------------------------- decimal constants
a1 = airyaizero(1)
K = 3 * (mpf(3) / 16) ** (mpf(1) / 3)
beta = 8 * mp.log(2) / mp.log(mpf("1.64"))
loss = 6 * mp.log(2) / mp.log(mpf("1.5"))
print("a_1 =", nstr(a1, 10), " K =", nstr(K, 9), " K a_1 =", nstr(K * a1, 9), " beta =", nstr(beta, 7), " l =", nstr(loss, 7))
for value, text in ((-a1, "2.33810741"), (K, "1.71707"), (-K * a1, "4.014697"), (beta, "11.209"), (loss, "10.257")):
    assert 0 <= value - mpf(text) < mpf(10) ** (-len(text.split(".")[1]))
assert beta - 1 < 11 and mpf("-2.33811") < a1 < mpf("-2.3381")
print("range for the exponent gamma_F: from", nstr(-mpf(7) / 12 + 1 - beta, 6), "to", nstr(-mpf(7) / 12 + 2, 6))
third = mpf(1) / 3
assert abs(3 * (mpf(1) / 4) ** (2 * third) * 3 ** third - K) < 1e-25               # integral of (4t)^(-2/3) over (0,3]
assert abs(3 * 3**third * mpf(4) ** (-2 * third) - K) < 1e-25                       # relaxed ternary trees
assert abs(K * 12 ** (2 * third) / 9 - 1) < 1e-25
assert mp.sqrt(24) / 16 < third and 2 * third * (mpf(24) / 25) ** 1.5 > 0.62 and Fr(2, 9) - Fr(5, 32) == Fr(19, 288) > Fr(1, 16)
assert -a1 * 5 / 6 < 1.95 and 1.95**2 / 3 < 1.3 and 2.33 < -a1 < 2.34
assert -6.3 + 2.34 * 1.7 + 1.1 < 0 and 7 * exp(-0.1) > 6.3 and 7 * exp(-3.33) < 1
assert 2 / 3 + exp(-0.25) / 3 < 0.93 and 2 / 3 * exp(0.25) + exp(-0.25) / 6 < 0.986 < 1 - 2 / 150
assert abs(quad(lambda t: t * t * mp.exp(-t * t / 4), [0, 10, 40]) - 2 * mp.sqrt(mp.pi)) < 1e-15
slope = airyai(a1, derivative=1)
assert abs(quad(lambda x: airyai(x + a1) ** 2, [0, 2, 5, 12, 30]) - slope**2) < 1e-15
print("the numerical constants in the sections on the Airy constant are correct; Ai'(a_1) =", nstr(slope, 8))
