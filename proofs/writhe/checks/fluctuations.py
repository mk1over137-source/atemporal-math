"""Exact score counts, second moments and an independent count by compositions.

Run with python3 -I -B fluctuations.py. Python 3.11+, standard library only.
All probabilities and moments use integer counts. Only the displayed ratios
to the asymptotic estimate use a decimal approximation to pi.
"""
from collections import defaultdict
from decimal import Decimal, localcontext
from math import comb

PI = Decimal("3.14159265358979323846264338327950288419716939937510582097494459")
ROWS = (4, 8, 11, 16, 50, 100, 200, 400, 800)


def zero_compositions(n):
    """Choose the signs of the blocks, then their lengths (at least two)."""
    total = 0
    # A positive block of length l contributes 4*l-2. If j of 2r blocks
    # are positive, the sum of their lengths must be (n+j-r)/2.
    for r in range(1, n//4 + 1):
        for j in range(1, 2*r):
            length, rem = divmod(n+j-r, 2)
            k = 2*r-j
            if rem or length < 2*j or n-length < 2*k:
                continue
            total += (comb(2*r, j) * comb(length-j-1, j-1)
                      * comb(n-length-k-1, k-1))
    return total


def advance(center, right, bottom):
    # State is the current position of the original end c. A right/bottom
    # excursion starts and ends with +3/-3 and each loop contributes +4/-4.
    c, b, d = (defaultdict(int) for _ in range(3))
    for s, v in center.items():
        b[s+3] += v
        d[s-3] += v
    for s, v in right.items():
        c[s+3] += v
        b[s+4] += v
    for s, v in bottom.items():
        c[s-3] += v
        d[s-4] += v
    return c, b, d


def main():
    center, right, bottom = {0: 1}, {}, {}
    print("n  Var(S)  P(S=0)  P(S=0)*sqrt(22*pi*n)")
    for n in range(1, max(ROWS)+1):
        center, right, bottom = advance(center, right, bottom)
        sign = (-1)**n
        count = sum(center.values())
        assert 3*count == 2**n + 2*sign
        assert count + sum(right.values()) + sum(bottom.values()) == 2**n
        assert all(s % 2 == 0 and center.get(-s) == v for s, v in center.items())
        second = sum(s*s*v for s, v in center.items())
        assert 3*second == (44*n-56)*2**n + 48 + (16*n+8)*sign
        if n >= 2:
            assert 3*(second-(44*n-56)*count) == 48 + (120-72*n)*sign
        if n in ROWS:
            zero = center.get(0, 0)
            assert zero == zero_compositions(n)
            with localcontext() as ctx:
                ctx.prec = 50
                p = Decimal(zero)/count
                ratio = p*(22*PI*n).sqrt()
                print(f"{n:3}  {Decimal(second)/count:10.3f}  {p:.8f}  {ratio:.6f}")
    print("Exact second moments verified through n =", max(ROWS))
    print("All displayed zero counts agree with the composition sum.")


if __name__ == "__main__":
    main()
