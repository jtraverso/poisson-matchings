"""Exact endpoint check for the capped, unequal-mean bound on K8.

Run with Python 3.8 or later. All numbers in the comparison are rationals.
"""

from collections import Counter
from fractions import Fraction
from math import comb, factorial


def perfect_matchings(vertices):
    if not vertices:
        yield frozenset()
        return
    first = vertices[0]
    for i in range(1, len(vertices)):
        partner = vertices[i]
        remaining = vertices[1:i] + vertices[i + 1:]
        for matching in perfect_matchings(remaining):
            yield matching | {(first, partner)}


def exponential_bounds(x, degree):
    """Taylor sum below exp(x); geometric bound on its remaining terms."""
    if not 0 <= x < degree + 2:
        raise ValueError("Taylor bound requires 0 <= x < degree + 2")
    lower = sum(x**j / factorial(j) for j in range(degree + 1))
    next_term = x**(degree + 1) / factorial(degree + 1)
    return lower, lower + next_term / (1 - x / (degree + 2))


def verify():
    t = Fraction(25, 12)
    deficit = Fraction(539759, 10**6)
    cap = Fraction(1, 7)
    residual = deficit - 3 * cap
    if not 0 < residual < cap:
        raise AssertionError("The vertex must have three full deficits and one residual")

    full_edges = {(0, 1), (2, 3), (4, 5)}
    fourth_edge = (6, 7)
    counts = Counter(
        (len(matching & full_edges), int(fourth_edge in matching))
        for matching in perfect_matchings(tuple(range(8)))
    )
    expected_counts = {(0, 0): 60, (0, 1): 8, (1, 0): 24,
                       (1, 1): 6, (2, 0): 6, (3, 1): 1}
    if counts != expected_counts or sum(counts.values()) != 105:
        raise AssertionError(f"Perfect-test incidence counts: {counts}")

    a = 1 / exponential_bounds(t * cap, 14)[0]
    b = 1 / exponential_bounds(t * residual, 14)[0]
    multiplier = exponential_bounds(4 * t * cap, 14)[1]
    average_upper = multiplier * sum(
        count * a**i * b**j for (i, j), count in counts.items()
    ) / 105

    denominators = (1, 7, 35, 105, 105)
    hit_lower = sum(
        ((1 - deficit) * comb(4, j) + deficit * comb(3, j))
        * t**j / denominator
        for j, denominator in enumerate(denominators)
    )
    if hit_lower != (1505981 - 482225 * deficit) / 435456:
        raise AssertionError(f"Unexpected value of the hit polynomial: {hit_lower}")
    if hit_lower - average_upper <= Fraction(4, 10**7):
        raise AssertionError("Insufficient margin in the exponential comparison")

    print("PASS: 105 perfect tests; exact degree-14 Taylor bounds.")
    print("At mass 3.460241 and activity 25/12, the gap exceeds 4/10^7.")


if __name__ == "__main__":
    verify()
