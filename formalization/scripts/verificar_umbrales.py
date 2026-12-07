#!/usr/bin/env python3
"""Exact checks for the Poisson upper-transform criteria (Python 3, standard library).

For a support of matching number s, the extremal r-th factorial coefficient
is (s)_r * alpha_r, where alpha_r is the probability of including r prescribed
disjoint objects. We compare all coefficients with (s*p)^r and independently
enumerate small set partitions. The finite checks supplement the general proofs.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial


def falling(n, r):
    """Falling factorial of a nonnegative integer, including zero when r > n."""
    return comb(n, r) * factorial(r)


def check_threshold(kind, parameters, s, probabilities, predicted):
    """Require the predicted criterion to agree with every factorial coefficient."""
    mean = s * probabilities[1]
    holds = all(
        falling(s, r) * probabilities[r] <= mean**r
        for r in range(2, min(s, len(probabilities) - 1) + 1)
    )
    if holds != predicted:
        raise AssertionError((kind, parameters, s, predicted, holds))


def check_fixed_size_matchings():
    count = 0
    for n in range(2, 37):
        for k in range(1, n // 2 + 1):
            probabilities = [
                Fraction(2**r * falling(k, r), falling(n, 2*r))
                for r in range(k + 1)
            ]
            for s in range(1, n // 2 + 1):
                predicted = n == 2 or 2*k < n or 2*s < n
                check_threshold("matching", (n, k), s, probabilities, predicted)
                count += 1
    return count


def partition_probabilities(n, q):
    """Inclusion probabilities in a uniform partition of n elements into q-sets."""
    m = n // q
    return [
        Fraction(factorial(q)**r * falling(m, r), falling(n, q*r))
        for r in range(m + 1)
    ]


def partition_threshold(n, q, s):
    boundary = Fraction(comb(n-q-1, q-1), comb(n-1, q-1))
    return Fraction(s-1, s) <= boundary


def check_partitions():
    count = 0
    for q in range(2, 8):
        for m in range(2, 21):
            n = q*m
            probabilities = partition_probabilities(n, q)
            for s in range(1, m + 1):
                predicted = partition_threshold(n, q, s)
                check_threshold("partition", (n, q), s, probabilities, predicted)
                count += 1
    return count


def check_transversals():
    count = 0
    for q in range(2, 9):
        for n in range(2, 31):
            probabilities = [Fraction(1, falling(n, r)**(q-1)) for r in range(n+1)]
            boundary = Fraction(n-1, n)**(q-1)
            for s in range(1, n + 1):
                predicted = Fraction(s-1, s) <= boundary
                check_threshold("transversal", (n, q), s, probabilities, predicted)
                count += 1
    return count


def enumerate_partitions(vertices, q):
    """Generate each partition once by exposing the block of the least vertex."""
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for others in combinations(rest, q-1):
        block = (first, *others)
        chosen = frozenset(others)
        remaining = tuple(v for v in rest if v not in chosen)
        for tail in enumerate_partitions(remaining, q):
            yield (block, *tail)


def check_by_counting(n, q):
    """Count hits on the first s marked disjoint q-sets for every possible s."""
    m = n // q
    marked = [tuple(range(i*q, (i+1)*q)) for i in range(m)]
    histograms = [Counter() for _ in range(m+1)]
    total = 0
    for partition in enumerate_partitions(tuple(range(n)), q):
        blocks = set(partition)
        hits = 0
        for s, block in enumerate(marked, 1):
            hits += block in blocks
            histograms[s][hits] += 1
        total += 1
    expected_total = factorial(n) // (factorial(q)**m * factorial(m))
    if total != expected_total:
        raise AssertionError(("partition count", n, q, total, expected_total))
    probabilities = partition_probabilities(n, q)
    for s in range(1, m+1):
        histogram = histograms[s]
        moments = [
            Fraction(sum(count * falling(x, r) for x, count in histogram.items()), total)
            for r in range(s+1)
        ]
        for r, observed in enumerate(moments):
            expected = falling(s, r) * probabilities[r]
            if observed != expected:
                raise AssertionError(("enumerated moment", n, q, s, r, observed, expected))
        holds = all(moments[r] <= moments[1]**r for r in range(2, s+1))
        if holds != partition_threshold(n, q, s):
            raise AssertionError(("enumerated threshold", n, q, s, holds))
    return total


def main():
    counts = (check_fixed_size_matchings(), check_partitions(), check_transversals())
    if counts != (3894, 1254, 3248):
        raise AssertionError(("parameter counts", counts))
    print(f"PASS fixed-size matchings: {counts[0]}")
    print(f"PASS partitions into equal blocks: {counts[1]}")
    print(f"PASS multipartite transversals: {counts[2]}")
    print(f"PASS exact parameter checks: {sum(counts)}")
    total = 0
    for n, q in [(6, 3), (9, 3), (12, 3), (8, 4), (12, 4), (8, 2), (10, 2)]:
        num = check_by_counting(n, q)
        print(f"PASS direct counts n={n}, q={q}, all s=1..{n//q}: {num} partitions")
        total += num
    print(f"PASS directly enumerated partitions: {total}")


if __name__ == "__main__":
    main()
