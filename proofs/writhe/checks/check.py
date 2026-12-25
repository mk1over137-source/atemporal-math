"""Compare all component orientations against the proposed bivariate series.
Run with Python 3.10+ (standard library), without -O.
"""
from collections import Counter
from itertools import product

def arrow_sum(word, b):
    """Hold the NW arrow positive. b is the initial NE arrow."""
    c, d = -1, -b
    total = -b
    for letter in word:
        if letter == 'L':
            total -= c*d
            c, d = d, c
        else:
            total += b*c
            b, c = c, b
    if c == -1 and b == -d:
        return total - b
    return None

def tally(n):
    result = Counter()
    for word in product("LR", repeat=n):
        u = arrow_sum(word, 1)
        v = arrow_sum(word, -1)
        assert u is not None or v is not None
        if None not in (u, v):
            assert (u+v) % 2 == 0
            result[(u+v)//2, word.count('R')-word.count('L')] += 1
    return result

def check(limit):
    series = []
    print("length  words  two_components  sum_S_squared  zero_S")
    for n in range(limit+1):
        table = Counter({(0, 0): 1}) if n == 0 else Counter()
        for k in range(2, n+1):
            for (m,d), multiplicity in series[n-k].items():
                for sign in [-1, 1]:
                    table[m+sign*(k-2), d+sign*(4-k)] += multiplicity
        assert table == tally(n)
        series.append(table)
        assert sum(table.values()) == (2**n+2*(-1)**n)//3
        scores = Counter()
        for (m,d), count in table.items():
            scores[7*m+3*d] += count
        assert all(scores[s] == scores[-s] and s % 2 == 0 for s in scores)
        print(n, 2**n, sum(scores.values()), sum(c*s*s for s,c in scores.items()), scores[0])
if __name__ == "__main__":
    check(16)
