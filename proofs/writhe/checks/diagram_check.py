"""Trace the section 2 drawings, including the outside crossing, on the sphere.

Run python3 -I -B diagram_check.py. Python 3.10+ and the adjacent check.py
are sufficient. The geometric computation uses no per-letter crossing signs
or face increments. Only compare() consults the word model.

The clockwise port orders, overpasses and initial white sector are inputs.
Crossing signs follow the right-hand rule. This tests the consequences of
that drawing through length 16. It cannot establish a convention used in another source
or a result for all lengths. The three external example values are from
Hauke Reddmann, https://mathoverflow.net/questions/509245.
"""
from itertools import product
from pathlib import Path
from runpy import run_path


def projection(word):
    """At vertex v, half-edges 4v + (0,1,2,3) run clockwise from NW.

    The two strands use opposite slots. The overpass is identified by
    the parity of its slots. 'edge' pairs slots at opposite ends of an edge.
    """
    edge = [-1] * (4 * (len(word) + 2))
    over = []

    def crossing(parity):
        base = 4 * len(over)
        over.append(parity)
        return range(base, base + 4)

    def join(x, y):
        assert edge[x] == edge[y] == -1
        edge[x], edge[y] = y, x

    a, b, c, d = crossing(0)
    for letter in word:
        if letter == 'R':
            old_b, new_b, new_c, old_c = crossing(0)
            join(b, old_b)
            join(c, old_c)
            b, c = new_b, new_c
        else:
            old_d, old_c, new_c, new_d = crossing(0)
            join(d, old_d)
            join(c, old_c)
            c, d = new_c, new_d
    # Gluing the complementary disc reverses the cyclic boundary order.
    end_a, end_d, end_c, end_b = crossing(1)
    for x, y in ((a, end_a), (b, end_b), (c, end_c), (d, end_d)):
        join(x, y)
    assert -1 not in edge
    for h, k in enumerate(edge):
        # Over and under alternate along every edge.
        assert (h % 2 == over[h // 4]) != (k % 2 == over[k // 4]), word
    return edge, over


def clockwise(h):
    return h + 1 if h % 4 != 3 else h - 3


def faces(edge):
    """Sector h lies between h and its clockwise neighbour.

    Enter along h and leave along its clockwise neighbour. The edge
    pairing then tells us where the same face next meets a crossing.
    At a vertex h ^ 2 is the opposite slot (toggle the second bit).
    """
    face = [-1] * len(edge)
    dual = []
    for start in range(len(edge)):
        if face[start] != -1:
            continue
        h = start
        while face[h] == -1:
            face[h] = len(dual)
            h = edge[clockwise(h)]
        assert h == start
        dual.append([])
    # Connected spherical projection with V crossings and 2V edges.
    assert len(dual) == len(edge) // 4 + 2
    for h, f in enumerate(face):
        assert f != face[h ^ 2], "same face in opposite sectors"
        g = face[clockwise(h)]
        dual[f].append(g)
        dual[g].append(f)
    colours = [0] * len(dual)
    colours[face[1]] = 1  # The sector between b and c starts white.
    stack = [face[1]]
    while stack:
        f = stack.pop()
        for g in dual[f]:
            if not colours[g]:
                colours[g] = -colours[f]
                stack.append(g)
            assert colours[g] == -colours[f]
    assert 0 not in colours
    return colours.count(1), colours.count(-1)


def components(edge):
    """Traverse straight across each crossing and choose one base orientation."""
    strand = [-1] * len(edge)
    outward = [0] * len(edge)
    count = 0
    for start in range(len(edge)):
        if strand[start] != -1:
            continue
        h = start
        while strand[h] == -1:
            strand[h] = strand[h ^ 2] = count
            outward[h], outward[h ^ 2] = 1, -1
            h = edge[h] ^ 2
        assert h == start
        count += 1
    return count, strand, outward


def oriented_sums(edge, over):
    """Use Cartesian tangent determinants for every component orientation.

    Vectors at NW, NE, SE, SW point away from the crossing, with y up.
    The right-hand rule makes a crossing positive when
    det(over tangent, under tangent) > 0, as in the Gauss linking integral.
    """
    rays = ((-1, 1), (1, 1), (1, -1), (-1, -1))
    count, strand, outward = components(edge)
    for flips in product((-1, 1), repeat=count):
        arrows = [sign * flips[s] for sign, s in zip(outward, strand)]
        total = self_sum = 0
        for vertex, top in enumerate(over):
            u, o = 4 * vertex + 1 - top, 4 * vertex + top
            ux, uy = rays[u % 4]
            ox, oy = rays[o % 4]
            det = (ox * uy - oy * ux) * arrows[u] * arrows[o]
            sign = 1 if det > 0 else -1
            total += sign
            if strand[u] == strand[o]:
                self_sum += sign
        # Normalize the initial a arrow to +1 by simultaneous reversal.
        yield arrows[0] * arrows[1], total, self_sum


def compare(word, arrow_sum):
    edge, over = projection(word)
    white, black = faces(edge)
    rows = list(oriented_sums(edge, over))
    assert white == 2 + word.count('R') and black == 2 + word.count('L'), word
    expected = {b: arrow_sum(word, b) for b in (-1, 1)}
    for b in expected:
        observed = [total for rel, total, _ in rows if rel == b]
        assert observed == ([] if expected[b] is None else [expected[b]] * 2), word
    self_sum = rows[0][2]
    assert all(m == self_sum for _, _, m in rows), word
    assert sum(t for _, t, _ in rows) == self_sum * len(rows), word
    return len(rows), white, black, self_sum, 7 * self_sum + 3 * (white - black)


def main():
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    arrow_sum = run_path(str(Path(__file__).with_name("check.py")))["arrow_sum"]
    print("Example   orientations  W  B   M    S")
    for word, score in (("R", 24), ("L", -24), ("LLR", 32), ("RLL", 32), ("LRL", -10)):
        o, w, b, m, s = compare(word, arrow_sum)
        assert s == score, word
        print(f"{word:8} {o:13} {w:2} {b:2} {m:3} {s:4}")
    print("length   words   two_components   orientations")
    words = two = orientations = 0
    for n in range(17):
        count = pairs = arrows = 0
        for letters in product("LR", repeat=n):
            o, *_ = compare("".join(letters), arrow_sum)
            count += 1
            pairs += o == 4
            arrows += o
        print(f"{n:6} {count:7} {pairs:16} {arrows:14}")
        words += count
        two += pairs
        orientations += arrows
    print(f"Total  {words:7} {two:16} {orientations:14}")
    print("All face counts, opposite-sector checks, alternation and oriented signs passed.")


if __name__ == "__main__":
    main()
