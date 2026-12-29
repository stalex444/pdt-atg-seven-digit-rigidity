"""Optional independent calculation of the seven-digit inverse result.

Run with Python 3 and SymPy. This script reads no Lean files or tables.
"""
from collections import Counter
from itertools import combinations_with_replacement, product

from sympy import Poly, ZZ, oo, symbols


x = symbols("x")


def possible_factors():
    """Factor the normalized nonzero differences of two seven-bit words."""
    factors = set()
    for degree in range(1, 7):
        for middle in product((-1, 0, 1), repeat=degree - 1):
            for sign in (-1, 1):
                p = Poly.from_list([1, *middle, sign], x, domain=ZZ)
                factors.update(f for f, _ in p.factor_list()[1])
    for f in sorted(factors, key=lambda p: (p.degree(), p.all_coeffs())):
        if f.eval(1) == 0:  # The irreducible factor x - 1 is out of range.
            continue
        roots = f.count_roots(1, oo)
        if roots:
            if roots != 1:
                raise ValueError(f"Multiple roots above one for {f}")
            yield f.as_expr()


def readings(f):
    """Use the remainder of each word polynomial as its exact reading label."""
    divisor = Poly(f, x, domain=ZZ)
    result = []
    for w in range(128):
        bits = [int(digit) for digit in format(w, "07b")]
        word = Poly.from_list(bits, x, domain=ZZ)
        result.append(tuple(word.rem(divisor).all_coeffs()))
    return result


def components(a, b, digits=7):
    """Union words separately for each reading, then return component IDs."""
    parent = list(range(2**digits))

    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for table in (a, b):
        first = {}
        for i in range(len(parent)):
            j = first.setdefault(table[i], i)
            parent[root(i)] = root(j)
    return [root(i) for i in range(len(parent))]


def main():
    tables = {f: readings(f) for f in possible_factors()}
    tables[None] = list(range(128))  # All bases with no ties.
    winners, spectrum = [], set()
    tested = 0
    for f, g in combinations_with_replacement(tables, 2):
        count = len(set(components(tables[f], tables[g])))
        tested += 1
        if count <= 23:
            spectrum.add(count)
        if count == 23:
            winners.append({f, g})

    cubic, quartic = x**3 - x - 1, x**4 - x - 1
    if (len(tables), tested) != (143, 10296):
        raise ValueError((len(tables), tested))
    if winners != [{cubic, quartic}] or sorted(spectrum) != [11, 13, 15, 16, 19, 23]:
        raise ValueError((winners, spectrum))
    a, b, rival = tables[cubic], tables[quartic], tables[x**4 - x**2 - 1]
    if Counter(Counter(components(a, b)).values()) != {1: 20, 2: 2, 104: 1}:
        raise ValueError("Unexpected class sizes")
    for other, last in [(b, 23), (rival, 19)]:
        counts = [len(set(components(a, other, n))) for n in range(8)]
        five = components(a, other, 5)
        same_class = five[3] == five[16]
        if counts != [1, 2, 4, 8, 14, 20, 23, last] or same_class != (last == 23):
            raise ValueError("Unexpected shorter comparison")
    print(f"{tested} unordered cases. Counts at most 23: {sorted(spectrum)}")
    print(f"Unique pair giving 23: {cubic} and {quartic}")


if __name__ == "__main__":
    main()
