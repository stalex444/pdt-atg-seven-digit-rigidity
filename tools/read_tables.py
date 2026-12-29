#!/usr/bin/env python3
"""Print and cross-check the finite tables. Only standard Python is used.

This optional reader is independent of Lake. The implication from arbitrary
real bases to these cases is proved in Bounds.lean, not assumed from a scan.
"""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import re

PROJECT = Path(__file__).resolve().parents[1]


def read_table(i):
    source = (PROJECT / f"Zone{i}.lean").read_text(encoding="utf-8")
    p = re.search(r"def f\d+ .* := (.+)", source)[1]
    t = int(re.search(r"def tab\d+ : ℕ := (\d+)", source)[1])
    return p, [(t >> (8 * j)) & 255 for j in range(128)]


def groups(a, b, length=7):
    words = range(1 << length)
    pairs = [defaultdict(set), defaultdict(set)]
    for i in words:
        pairs[0][a[i]].add(i)
        pairs[1][b[i]].add(i)
    unseen = set(words)
    while unseen:
        start = min(unseen)
        todo, reached = {start}, set()
        while todo:
            v = todo.pop()
            reached.add(v)
            todo.update((pairs[0][a[v]] | pairs[1][b[v]]) - reached)
        unseen.difference_update(reached)
        yield sorted(reached)


def residue(w, x):
    return sum(((w >> i) & 1) * x**i for i in range(6)) % 23


def main():
    tables = []
    for i in range(8):
        poly, table = read_table(i)
        tables.append(table)
        print(f"{i}  {poly:20s} {len(set(table)):3d} values")
    print("Seven-place counts, upper triangle")
    values = defaultdict(list)
    for i, j in combinations_with_replacement(range(8), 2):
        k = len(list(groups(tables[i], tables[j])))
        values[k].append((i, j))
        if i == j:
            print("   " * i, end="")
        print(f"{k:3d}", end="\n" if j == 7 else "")
    assert sorted(k for k in values if k <= 23) == [11, 13, 15, 16, 19, 23]
    assert values[23] == [(1, 3)]
    for j in [3, 5]:
        seq = [len(list(groups(tables[1], tables[j], n))) for n in range(8)]
        assert seq == [1, 2, 4, 8, 14, 20, 23, 23 if j == 3 else 19]
        print(f"Pairs (1,{j}) with 0 through 7 places", seq)
    collisions = [(i, j) for i, j in combinations(range(64), 2)
                  if all(residue(i, z) == residue(j, z) for z in (10, 12))]
    assert collisions == [(18, 37), (26, 45)]
    print("Simultaneous residue collisions", collisions)
    blocks = list(groups(tables[1], tables[3], 6))
    assert all([word] in blocks for pair in collisions for word in pair)
    print("Seven-place common classes of the selected pair")
    for group in groups(tables[1], tables[3]):
        print(" ".join(f"{w:07b}" for w in group))


if __name__ == "__main__":
    main()
