"""Exact checks of the two cases in the prefix argument. No geometry."""
from itertools import accumulate, product

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def check_list(bits, e, denominator):
    """Use tau = 1/denominator. All quantities below are integers."""
    n = len(bits)
    counts = [0, *accumulate(bits)]
    marks = counts[n]
    assert 2 * marks >= e
    scores = [2*denominator*counts[i] - (denominator-1)*i
              for i in range(min(n, e)+1)]
    best = max(scores)
    if 2*best <= e:
        assert n >= e
        # Weights 1 after index i, zero before. Their nonnegative
        # combinations generate every nonnegative nondecreasing list.
        for i in range(e):
            assert e-i <= 4*(marks-counts[i])
        return 1, 0
    tested = 0
    for q, score in enumerate(scores):
        if score != best:
            continue
        tested += 1
        assert 4*denominator*q >= e and 1 <= q <= e
        for i in range(q):
            marked = counts[q]-counts[i]
            signed = q-i-2*marked
            assert signed*denominator <= q-i
            assert signed*e*denominator <= 16*q*(marks-counts[i])
    return 0, tested


if __name__ == "__main__":
    terminal = reductions = cases = 0
    for n in range(1, 12):
        for bits in product((0, 1), repeat=n):
            for e in range(1, 2*sum(bits)+1):
                for denominator in [2, 3, 100, 801]:
                    t, r = check_list(bits, e, denominator)
                    cases += 1
                    terminal += t
                    reductions += r
    print(f"All binary lists through length 11: {cases} admissible cases")
    print(f"Terminal cases: {terminal}")
    print(f"Nonterminal maximizing prefixes including ties: {reductions}")
