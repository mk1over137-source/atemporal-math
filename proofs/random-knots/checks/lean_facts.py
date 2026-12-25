"""Test the three facts about knots that the Lean proof assumes, for the Casson invariant (order 2).

The facts are the fields of `IsFiniteType` in lean/PetalStar.lean. A choice c has one bit for each
pair of strands. The number V(c) is the Casson invariant of the ordinary star diagram, where two
strands cross if they are not cyclic neighbours. The bits of cyclic neighbours are ignored.
"""
import itertools
import random

import numpy as np

from knots import casson


def star(size, over):
    """Gauss diagram of the star diagram. `over[i, j]`, i < j, says that strand i passes over j."""
    first, last = np.triu_indices(size, 2)  # pairs i, j with j >= i + 2
    keep = ~((first == 0) & (last == size - 1))
    first, last = first[keep], last[keep]

    def place(a, b):
        d = b - a
        return np.where(d % 2 == 0, -d / size, np.where(d > 0, 1 - d / size, -1 - d / size))

    label = np.arange(len(first))
    order = np.argsort(np.concatenate([first + .5 + .4 * place(first, last),
                                       last + .5 + .4 * place(last, first)]))
    top = np.array([over[i, j] for i, j in zip(first, last)], bool)
    sign = np.where((last - first) % 2 == 0, 1, -1) * np.where(top, 1, -1)
    return np.concatenate([label, label])[order], np.concatenate([top, ~top])[order], sign


def value(size, over):
    return casson(*star(size, over)) if size > 3 else 0


def of_heights(h):
    return {(i, j): h[i] > h[j] for i, j in itertools.combinations(range(len(h)), 2)}


def alternating_sum(size, over, crossings):
    total = 0
    for r in range(len(crossings) + 1):
        for flipped in itertools.combinations(crossings, r):
            total += (-1) ** r * value(size, {**over, **{p: not over[p] for p in flipped}})
    return total


def main():
    random.seed(3)
    three = two = ignored = 0
    for size in (5, 7, 9):
        pairs = list(itertools.combinations(range(size), 2))
        real = [(i, j) for i, j in pairs if 1 < j - i < size - 1]
        for _ in range(1500):
            over = {p: random.random() < .5 for p in pairs}
            chosen = random.sample(real, 3)
            three += alternating_sum(size, over, chosen) != 0
            two += alternating_sum(size, over, chosen[:2]) != 0
        for _ in range(100):
            over = {p: random.random() < .5 for p in pairs}
            neighbours = random.choice([p for p in pairs if p not in real])
            ignored += alternating_sum(size, over, [neighbours, *random.sample(real, 2)]) != 0
    print(f"alternating: {three} of 4500 sums over three crossings are not zero")
    print(f"             {two} of 4500 sums over two crossings are not zero, so the order is two")
    print(f"             {ignored} of 300 sums over an ignored bit and two crossings are not zero")

    bad = knotted = 0
    for size in (5, 7, 9, 11):
        for _ in range(500):
            h = random.sample(range(size), size)
            v = value(size, of_heights(h))
            bad += v != value(size, of_heights([(x + 1) % size for x in h]))
            knotted += v != 0
    print(f"rotate:      {bad} failures in 2000 petal diagrams, {knotted} with a nonzero value")

    bad = knotted = 0
    for size in (5, 7, 9, 11):
        for _ in range(500):
            h = random.sample(range(size), size)
            i, x = random.randrange(size + 1), random.randrange(-1, size) + .5
            longer = h[:i] + [x, x + random.choice((-.25, .25))] + h[i:]
            v = value(size, of_heights(h))
            bad += v != value(size + 2, of_heights(longer))
            knotted += v != 0
    print(f"remove:      {bad} failures in 2000 petal diagrams, {knotted} with a nonzero value")


if __name__ == "__main__":
    main()
