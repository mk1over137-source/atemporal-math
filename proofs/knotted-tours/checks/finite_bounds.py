"""Check Proposition 11, Theorem 12 and their table using rational enclosures.

Run with python3 -IB checks/finite_bounds.py from the folder above. The table comes from
the TeX source of the paper, or from its copy table.tex if the paper is not there.
"""
from fractions import Fraction as Q
from functools import cache
from math import isqrt
from pathlib import Path
import re

UNIT = 10**30
# Real.pi_gt_d20 and Real.pi_lt_d20 in Mathlib.Analysis.Real.Pi.Bounds.
PI_LO = 314159265358979323846 * 10**10
PI_HI = PI_LO + 10**10


def ceil_ratio(a, b):
    return -(-a // b)


@cache
def gain(k):
    """Enclose UNIT * (1 - beta(k)) in integers, rounding outwards."""
    if k < 2:
        return 0, 0
    root = isqrt(2 * UNIT**2)

    def term(r):
        # gamma * sqrt(r+1) / r = 6 sqrt(2 pi (r+1)) / (r (2+sqrt(2))).
        low = isqrt(2 * PI_LO * (r + 1) * UNIT)
        high = isqrt(2 * PI_HI * (r + 1) * UNIT) + 1
        return (6 * low * UNIT // (r * (2 * UNIT + root + 1)),
                ceil_ratio(6 * high * UNIT, r * (2 * UNIT + root)))

    a, b = term(k)
    c, d = (min(x, 3 * UNIT // 4) for x in term(k - 1))
    return (UNIT - min(3 * UNIT // 4 + ceil_ratio(d, 4), 2 * b + d),
            UNIT - min(3 * UNIT // 4 + c // 4, 2 * a + c))


@cache
def proposition(m):
    """Bin(m,10/63), with weights relative to the mode to keep integers small."""
    mode = 10 * (m + 1) // 63
    low, high = (UNIT * x for x in gain(mode))
    mass_lo = mass_hi = UNIT
    for direction in (-1, 1):
        k = mode
        a = b = UNIT
        while 0 <= k + direction <= m:
            if direction == 1:
                num, den = 10 * (m - k), 53 * (k + 1)
            else:
                num, den = 53 * k, 10 * (m - k + 1)
            a, b = a * num // den, ceil_ratio(b * num, den)
            k += direction
            lo, hi = gain(k)
            low += a * lo
            high += b * hi
            mass_lo += a
            mass_hi += b
    return Q(low, mass_hi * UNIT), Q(high, mass_lo * UNIT)


def tail(n, k):
    """Probability that Bin(n,1/9) is at least k."""
    if k > n:
        return Q(0)
    term = 8**n
    below = 0
    for j in range(k):
        below += term
        term = term * (n - j) // (8 * (j + 1))
    return 1 - Q(below, 9**n)


@cache
def parity(m):
    """First inequality of Theorem 12. Omitted terms contribute at most 2^-40 / 8."""
    total = Q(0)
    for j in range(1, 41):
        k = 1 if j == 1 else 4 * j - 6
        if k > m:
            return total, total
        total += tail(m + k, 2 * k) / (8 * 2**j)
    return total, min(Q(1, 8), total + Q(1, 8 * 2**40))


def both(n):
    lo, hi = parity(n // 16)
    other = tail(n // 8, 2) / 16
    return proposition(n // 8), (max(lo, other), max(hi, other))


def check():
    for m, denominator in [(110, 16), (506, 8), (1969, 4), (4414, 2)]:
        assert proposition(m-1)[1] < Q(1, denominator) < proposition(m)[0]
        print(f"Proposition 11 crosses 1/{denominator} at {8*m} vertices.")
    for n, bound in [(416, Q(1,16)), (1000, Q("0.0924")), (1488, Q("0.10")),
                     (4096, Q("0.12")), (10000, Q("0.1248"))]:
        assert parity(n // 16)[0] > bound
    # Both functions are constant between successive multiples of eight.
    # Once Proposition 11 exceeds 1/8 it dominates both parity estimates.
    for n in range(16, 4049, 8):
        a, b = both(n)
        assert (b[0] > a[1]) if 416 <= n <= 3671 else (a[0] > b[1]), n
    print("Parity thresholds and dominance range 416 to 3671 confirmed.")

    here = Path(__file__).resolve()
    paper = here.parents[1] / "main.tex"
    source = (paper if paper.exists() else here.with_name("table.tex")).read_text()
    table = source.split("Knotted fraction", 1)[1].split(r"\bottomrule", 1)[0]
    rows = [re.findall(r"\$([\d.^]+)", row) for row in table.splitlines() if "&" in row]
    assert len(rows) == 12
    for label, p, q, r in rows:
        n = 10**int(label[3:]) if label.startswith("10^") else int(label)
        a, b = both(n)
        combined = max(a[0], b[0]), max(a[1], b[1])
        for (lo, hi), value, strict in [(a, p, False), (b, q, True),
                                        (combined, r, a[1] < Q(1, 8))]:
            lower = Q(value) / 100
            upper = lower + Q(1, 10**7)
            # Each finite Arf bound is strictly less than 1/8 since t_1 < 1.
            assert lower <= lo <= hi and (hi < upper or strict and hi == upper == Q(1, 8)), n
    print("All 36 displayed percentages agree after rounding down.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all comparisons are checked.")
    check()
