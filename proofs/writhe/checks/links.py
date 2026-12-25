"""Links, linking numbers and signatures for the words of Section 2.

Run with python3 -I -B links.py. Python 3.11+, standard library only.

1. Every word through length 12 is matched with its two-bridge type (p,q).
   Reversal inverts q modulo p. Signatures and linking numbers obtained from
   the arrows are compared with the classical sums of Shinohara and Tuler,
   which use (p,q) alone and know nothing about the diagrams.
2. The closed joint generating function is compared with all words.
3. Second moments and zero counts come from integer recursions.
4. The joint local limit is compared with exact counts at every lattice point.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import exp, gcd, pi, sqrt


def two_bridge(word):
    u, v = 1, 1
    for letter in word:
        if letter == 'R':
            u += v
        else:
            v += u
    return u + v, v


def classical(p, q):
    """Shinohara and Tuler sums for odd q. Positive links have negative signature."""
    signature = -sum((-1)**(i*q//p) for i in range(1, p))
    linking = sum((-1)**((2*i-1)*q//p) for i in range(1, p//2+1))
    return signature, linking


def quotients(p, q):
    total = 0
    while q:
        total += p//q
        p, q = q, p % q
    return total


# A state is (port of the marked end, sign of the free end nearest port b,
# M, xi doubled, lambda doubled). The arrow at a is +1, so the mark carries -1
# and the two ends of the other strand carry opposite signs.
def start():
    return {('c', s, 0, 0, -s): 1 for s in (1, -1)}


def ends(port, s):
    others = [x for x in 'bcd' if x != port]
    return {port: -1, others[0]: s, others[1]: -s}


def step(state, letter):
    port, s, m, xi, lam = state
    e = ends(port, s)
    x, y = ('b', 'c') if letter == 'R' else ('c', 'd')
    unit = 1 if letter == 'R' else -1
    sign = unit*e[x]*e[y]
    if port in (x, y):
        # The marked end moves, so this crossing is mixed.
        return (y if port == x else x), s, m, xi-unit, lam+sign
    # Two free ends are exchanged. The nearest one to b changes sign.
    return port, -s, m+sign, xi-unit-sign, lam


def close(state):
    port, s, m, xi, lam = state
    return None if port != 'c' else (m, xi//2, (lam-s)//2)


def check_step():
    """step() keeps the end signs consistent with exchanging the two arrows."""
    for port in 'bcd':
        for s in (1, -1):
            for letter in 'RL':
                e = ends(port, s)
                x, y = ('b', 'c') if letter == 'R' else ('c', 'd')
                e[x], e[y] = e[y], e[x]
                new = step((port, s, 0, 0, 0), letter)
                assert ends(new[0], new[1]) == e, (port, s, letter)


def words(limit):
    print("length  two_component  palindromes  links  (words matched with (p,q))")
    seen = set()
    law = Counter()
    for n in range(limit+1):
        types = defaultdict(set)
        palindromes = 0
        for letters in product('LR', repeat=n):
            word = ''.join(letters)
            p, q = two_bridge(word)
            assert 0 < q < p and gcd(p, q) == 1 and (p, q) not in seen
            seen.add((p, q))
            assert quotients(p, q) == n+2
            p1, q1 = two_bridge(word[::-1])
            assert p1 == p and (q*q1-1) % p == 0
            rows = []
            for state in start():
                for letter in word:
                    state = step(state, letter)
                rows.append(close(state))
            assert (rows[0] is None) == (rows[1] is None) == (p % 2 == 1)
            if rows[0] is None:
                continue
            (m, xi, lam), (m1, xi1, lam1) = rows
            assert (m1, xi1, lam1) == (m, xi, -lam)
            assert 2*xi == -m-word.count('R')+word.count('L')
            ours = sorted((xi-k, k) for k in (lam, -lam))
            assert ours == sorted(classical(p, r) for r in (q, q-p)), word
            for row in rows:
                law[(n,)+row] += 1
            palindromes += word == word[::-1]
            types[p, min(q, q1)].add(word)
        count = sum(len(t) for t in types.values())
        assert all(t == {w, w[::-1]} for t in types.values() for w in t)
        assert 2*len(types) == count+palindromes
        assert palindromes <= 2**((n+1)//2)
        print(f"{n:6} {count:14} {palindromes:12} {len(types):6}")
    print("Reversal, crossing numbers, signatures and linking numbers agree.")
    return law


def times(f, g, limit):
    out = Counter()
    for k, x in f.items():
        for h, y in g.items():
            if k[0]+h[0] <= limit:
                out[tuple(i+j for i, j in zip(k, h))] += x*y
    return Counter({k: x for k, x in out.items() if x})


def plus(*terms):
    out = Counter()
    for c, f in terms:
        for k, x in f.items():
            out[k] += c*x
    return Counter({k: x for k, x in out.items() if x})


def closed_form(law, limit):
    even, odd = Counter(), Counter()
    for m in range(limit-1):
        (odd if m % 2 else even).update({(m+2, m, -1, 0): 1, (m+2, -m, 1, 0): 1})
    v = Counter({(0, 0, 0, 1): 1, (0, 0, 0, -1): 1})
    num = plus((1, v), (-2, even), (2, odd))
    rest = plus((1, times(v, even, limit)), (-1, times(even, even, limit)),
                (1, times(odd, odd, limit)))
    total, term = Counter(num), num
    while term:
        term = times(term, rest, limit)
        total = plus((1, total), (1, term))
    assert total == law
    print(f"Closed joint series equals the enumeration through length {limit}.")


def run(project, lengths):
    """Exact law of project(m, xi, lam) at the given lengths, all arrows on b."""
    table = Counter()
    for (port, s, m, xi, lam), x in start().items():
        table[port, s, project(m, xi, lam)] += x
    moves = {}
    for port in 'bcd':
        for s in (1, -1):
            for letter in 'RL':
                a, t, *d = step((port, s, 0, 0, 0), letter)
                moves.setdefault((port, s), []).append((a, t, project(*d)))
    for n in range(max(lengths)+1):
        if n in lengths:
            out = Counter()
            for (port, s, y), x in table.items():
                if port == 'c':
                    out[y+project(0, 0, -s)] += x
            assert 3*sum(out.values()) == 2*(2**n+2*(-1)**n)
            yield n, out
        new = Counter()
        for (port, s, y), x in table.items():
            for a, t, d in moves[port, s]:
                new[a, t, y+d] += x
        table = new


def moments(limit):
    # Doubled statistics, since xi and lambda are half-sums along the way.
    cases = (
        ("M", lambda m, x, k: 2*m, lambda n, e: Fraction(n)-Fraction(8, 3)),
        ("xi", lambda m, x, k: x, lambda n, e: Fraction(n, 3)+Fraction(2, 9)),
        ("lk", lambda m, x, k: k, lambda n, e: Fraction(2*n, 3)+Fraction(29, 18)+Fraction(9*e, 2)),
        ("sigma", lambda m, x, k: x-k, lambda n, e: n+Fraction(11, 6)+Fraction(9*e, 2)),
        ("S", lambda m, x, k: 8*m-6*x, lambda n, e: Fraction(44*n-56)),
    )
    for name, project, value in cases:
        for n, out in run(project, range(12, limit+1)):
            second = Fraction(sum(x*y*y for y, x in out.items()), 4*sum(out.values()))
            assert abs(second-value(n, (-1)**n)) < Fraction(200*n, 2**n), (name, n)
    print(f"Second moments agree with the stated constants for 12 <= n <= {limit}.")


def ratios():
    """Exact probabilities over words and their quotients by the limits in c."""
    print("  c   P(lk=0)    ratio     P(sigma=1) ratio     P(S=0)     ratio")
    lengths = (48, 49, 98, 99, 198, 199, 398, 399)
    lam = dict(run(lambda m, x, k: k, lengths))
    sig = dict(run(lambda m, x, k: x-k, lengths))
    score = dict(run(lambda m, x, k: 4*m-3*x, lengths))
    for n in lengths:
        c = n+2
        row = f"{c:3}"
        for law, value, limit in ((lam, 0, sqrt(3/(4*pi*c))), (sig, 2, sqrt(2/(pi*c))),
                                  (score, 0, sqrt(1/(22*pi*c)))):
            chance = law[n][value]/sum(law[n].values())
            row += f"  {chance:.7f}  {chance/limit:.5f}"
        print(row)


BASE = 1024


def pack(m, xi, lam):
    return (2*m*BASE+xi)*BASE+lam


def unpack(y):
    out = []
    for _ in range(2):
        low = (y+BASE//2) % BASE-BASE//2
        out.append(low)
        y = (y-low)//BASE
    lam, xi = out
    assert y % 2 == xi % 2 == lam % 2 == 0
    return y//2, xi//2, lam//2


def joint(lengths):
    print("  c  lattice points  largest error times c^(3/2)  limiting height at 0")
    height = 6*sqrt(3)/(2*pi)**1.5
    for n, out in run(pack, lengths):
        c, total, worst = n+2, sum(out.values()), 0
        exact = {unpack(y): x for y, x in out.items()}
        r = 4*int(sqrt(c))+2
        points = set(exact) | set(product(range(-r, r+1), repeat=3))
        for m, x, k in points:
            if (m-c) % 2 or (k-x-1) % 2:
                assert (m, x, k) not in exact
                continue
            gauss = height*exp(-(6*x*x+3*k*k+3*(m+x)**2)/(4*c))
            chance = exact.get((m, x, k), 0)/total
            worst = max(worst, abs(chance*c**1.5-gauss))
        print(f"{c:3} {len(exact):13} {worst:22.4f} {height:23.4f}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    check_step()
    law = words(12)
    closed_form(law, 12)
    moments(60)
    ratios()
    joint((14, 15, 30, 31, 62, 63))
