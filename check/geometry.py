"""Finite regression cases for the geometry, using only the standard library."""
from itertools import combinations_with_replacement, product
from math import prod

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def compress(points, axis):
    lines = {}
    for p in points:
        key = p[:axis] + p[axis+1:]
        lines[key] = lines.get(key, 0) + 1
    return {key[:axis] + (j,) + key[axis:]
            for key, size in lines.items() for j in range(size)}


def weight(points, axes):
    total = 0
    for k in range(2):
        level = {(x, y) for x, y, h in points
                 if not k or (x, y, 1-h) in points}
        for i in axes:
            level = compress(level, i)
        total += sum(2 ** ((x > 0) + (y > 0)) for x, y in level)
    return total


def expansion():
    # Two integer axes and a subgroup of order two.
    grid = list(product((-2, 3), (0, 1), range(2)))
    sets = [{p for i, p in enumerate(grid) if mask >> i & 1}
            for mask in range(1 << len(grid))]
    weights = [[weight(a, axes) for a in sets] for axes in ((0, 1), (1, 0))]
    count = 0
    for i, j in combinations_with_replacement(range(len(sets)), 2):
        sums = {(x+u, y+v, (h+k) % 2) for x, y, h in sets[i] for u, v, k in sets[j]}
        for w in weights:
            assert min(w[i], w[j]) <= len(sums)
            count += 1
    print(f"Weighted expansion, both orders and all unordered pairs: {count}")


def subgroup():
    # In Z/n, multiples of n/d form the unique subgroup of order d.
    count = 0
    for n in range(2, 41):
        for cutoff in range(1, n):
            d = max(t for t in range(1, cutoff+1) if n % t == 0)
            for m in (1, 2, 5, 50):
                length = cutoff // (4*m*d)
                parameters = list(product(range(0, n, n//d), range(-m*length, m*length+1)))
                assert len({(x+y) % n for x, y in parameters}) == len(parameters)
                size = (2*length+1)*d
                assert size <= cutoff <= 4*m*size
                count += 1
    print(f"Oversized cyclic subgroup, including zero radii: {count}")


def shrink():
    count = 0
    for r in range(4):
        for radii in product(range(1, 4), repeat=r):
            sizes = [(prod(2*k+1 for k in u), u)
                     for u in product(*(range(l+1) for l in radii))]
            full = max(sizes)[0]
            for n in range(1, full+2):
                size, u = max((k, u) for k, u in sizes if k <= n)
                assert min(full, n) <= 3*size
                for m in (1, 2, 4):
                    new = prod(2*(k//m)+1 for k in u)
                    assert new <= n and size <= (2*m)**r * new
                    count += 1
    print(f"Radius cutoffs and properness dilates, ranks zero to three: {count}")


def carries():
    # Twenty-seven translates of one 2-proper box tile [0,9^3).
    # Lifting them to separate digit coordinates does not preserve doubling.
    value = lambda z: sum(x * 9**i for i, x in enumerate(z))
    assert len({value(z) for z in product(range(-2, 3), repeat=3)}) == 5**3
    p = {value(z) for z in product(range(-1, 2), repeat=3)}
    t = {value(z) for z in product((1, 4, 7), repeat=3)}
    interval = {x+y for x in p for y in t}
    assert interval == set(range(9**3))
    sums = {x+y for x in interval for y in interval}
    lifted = {tuple(a+b for a, b in zip(x, y))
              for x in product(range(9), repeat=3) for y in product(range(9), repeat=3)}
    assert len(sums) < 2*len(interval) < len(lifted)
    print(f"Digit example: {len(interval)} points, {len(sums)} sums, {len(lifted)} lifted sums")


if __name__ == "__main__":
    expansion()
    subgroup()
    shrink()
    carries()
