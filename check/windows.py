"""Exact finite checks for the incidence and carry conventions on page 13."""
from itertools import product

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def example(order, period, length):
    # G = Z/(3*order), psi(j) = 3*j. The section is deliberately nonadditive.
    size = 3 * order
    section = (0, 4, -1)
    boxes = {}
    for x in range(size):
        c = x % 3
        j = (x - section[c]) // 3
        start = (period * j) // order
        cells = set()
        for offset in range(length):
            turns, pos = divmod(start - offset, period)
            lift = j - turns * order
            assert (section[c] + 3 * lift) % size == x
            assert pos * order <= period * lift < (pos + length) * order
            cells.add(pos)
            boxes.setdefault((c, pos), []).append((x, lift))
        assert len(cells) == length

    hits = [set() for _ in range(size)]
    count = 0
    for (c, a), (d, b) in product(boxes, repeat=2):
        out = (c + d) % 3
        shift = (section[c] + section[d] - section[out]) // 3
        base = a + b + period * shift // order
        sums = set()
        values = set()
        for (x, p), (y, q) in product(boxes[c, a], boxes[d, b]):
            total = (x + y) % size
            sums.add(p + q)
            values.add(total)
            assert total % 3 == out
            anchor = period * ((total - section[out]) // 3) // order
            for carry in (0, 1):
                target = (base + carry) % period
                hits[total].add(target)
                assert (anchor + 1 - target) % period < 2 * length + 2
                count += 1
        # Injectivity on the sum of two windows, even with nontrivial carries.
        assert len(sums) == len(values)
    assert all(0 < len(row) <= 2 * length + 2 for row in hits)
    return count


if __name__ == "__main__":
    cases = [example(n, p, k) for n in (5, 7, 9, 11)
             for p in (8, 16, 20, 32, 40) for k in range(1, p // 8 + 1)]
    print(f"Cyclic grids with three cosets: {len(cases)}")
    print(f"Output positions with carries: {sum(cases)}")
