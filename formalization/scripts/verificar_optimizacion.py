#!/usr/bin/env python3
"""Exact independent checks for the Poisson optimization. Python standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod

from verificar_umbrales import enumerate_partitions, falling


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        for pick in combinations(items, size):
            yield frozenset(pick)


def k8_laws():
    perfect = [frozenset(row) for row in enumerate_partitions(range(8), 2)]
    require(len(set(perfect)) == len(perfect) == 105, "number of perfect matchings")
    expected_hits = (60, 32, 12, 0, 1)
    for test in perfect:
        hits = Counter(len(outcome & test) for outcome in perfect)
        require(tuple(hits[i] for i in range(5)) == expected_hits, ("perfect histogram", test))
        excess = Q(sum(falling(i, 2) * count for i, count in hits.items()), 105) - Q(4, 7)**2
        require(excess == Q(4, 245), ("perfect factorial excess", test))
    print(f"PASS K8: 105 perfect tests x 105 outcomes; histogram {expected_hits}; excess 4/245")

    retain = Q(41, 160)
    law = Counter()
    for row in perfect:
        law[row] += retain / 105
        for edge in row:
            law[row - {edge}] += (1 - retain) / (4 * 105)
    require(sum(law.values()) == 1 and min(law.values()) > 0, "normalization")
    require(sum(len(row) * p for row, p in law.items()) == Q(521, 160), "retained mass")
    inclusions = Counter()
    for row, probability in law.items():
        for event in subsets(row):
            inclusions[event] += probability
    ranks = Counter(map(len, inclusions))
    require(tuple(ranks[i] for i in range(5)) == (1, 28, 210, 420, 105), "partial support")
    alpha = [(1 - r * (1-retain) / 4) / prod(7 - 2*i for i in range(r)) for r in range(5)]
    for event, probability in inclusions.items():
        require(probability == alpha[len(event)], ("retained inclusion", event))
    require(alpha[1] == Q(521, 4480) < Q(1, 7), "retained cap")
    # Reconstruct the test ray from the actual law. Check all five coefficients
    # independently for each test, including the constant and fourth-order terms.
    ray = [comb(4, r) * alpha[r] for r in range(5)]
    for test in perfect:
        hits = Counter()
        for row, probability in law.items():
            hits[len(test & row)] += probability
        for r, coefficient in enumerate(ray):
            actual = sum(comb(i, r)*p for i, p in hits.items())
            require(actual == coefficient, ("retained ray", test, r))
    require(factorial(4)*ray[4] > ray[1]**4, "fourth factorial comparison must fail")
    print(f"PASS retained law: {len(law)} outcomes, {len(inclusions)} disjoint inclusions, "
          f"105 complete rays, mass 521/160, p=521/4480")
    return ray


def shift_polynomial(coefficients, offset, scale):
    """Coefficients of p(offset + scale*u), ordered by ascending degree."""
    return [
        sum(c * comb(k, j) * offset**(k-j) * scale**j
            for k, c in enumerate(coefficients) if k >= j)
        for j in range(len(coefficients))
    ]


def check_ray(ray):
    # Coefficients of the degree-8 Taylor lower bound for exp(ray[1]*t).
    gap = [ray[1]**r / factorial(r) - (ray[r] if r < len(ray) else 0) for r in range(9)]
    require(gap[:2] == [0, 0], "Taylor residual must have a double zero")
    residual = gap[2:]
    degree = len(residual)-1
    points = [Q(0), Q(1), Q(3, 2), Q(13, 8), Q(7, 4), Q(2)]
    for lower, upper in zip(points, points[1:]):
        powers = shift_polynomial(residual, lower, upper-lower)
        bernstein = [sum(powers[j]*Q(comb(k, j), comb(degree, j)) for j in range(k+1))
                     for k in range(degree+1)]
        require(min(bernstein) > 0, ("Bernstein interval", lower, upper))
    require(min(shift_polynomial(residual, Q(2), Q(1))) > 0, "translated unbounded tail")
    print("PASS retained ray: 35 positive Bernstein coefficients and 7 positive tail coefficients")


def check_profile():
    profile = [8, 6, 6, 2]
    first_loss = profile[0] - profile[1]
    require(all(profile[0]-v <= i*first_loss for i, v in enumerate(profile)), "secant test")
    require(profile[2]-profile[3] > first_loss, "strict separation from local first differences")
    weights = [353, 41, 9, 1, 1]
    law = {outcome: Q(weights[len(outcome)], 576) for outcome in subsets(range(4))}
    require(sum(law.values()) == 1, "profile normalization")
    for event in subsets(range(4)):
        probability = sum(p for outcome, p in law.items() if event <= outcome)
        require(probability == Q(1, prod(profile[:len(event)])), ("profile inclusion", event))
    for r in range(5):
        require(Q(falling(4, r), prod(profile[:r])) <= Q(4, 8)**r, ("profile moment", r))
    print("PASS B=(8,6,6,2): all 16 inclusions, all secants, strict local failure at i=2")


def check_margin():
    def gap(deficit, square):
        return (Q(271, 112) - Q(309, 560)*deficit
                - Q(28289, 12005) * (1-Q(3, 14)*deficit+Q(9, 280)*(square+Q(4, 7)*deficit)))
    limit = Q(99, 200)
    margin = Q(38945493, 941192000000)
    # Exact affine reconstruction. Nonpositive slopes force the minimum at (limit, limit^2)
    # whenever D <= limit and Q <= limit*D.
    slope_d = gap(1, 0)-gap(0, 0)
    slope_q = gap(0, 1)-gap(0, 0)
    require(slope_q < 0 and slope_d+limit*slope_q < 0, "worst corner")
    require(gap(limit, limit**2) == margin > 0, "sharp deficit margin")
    print(f"PASS exact deficit margin {margin} at D={limit}, Q=D^2")


def check_thresholds():
    count_trans = count_blocks = 0
    for n in range(2, 33):
        for d in range(1, 9):
            bound = Q(n**d, n**d - (n-1)**d)
            threshold = int(bound)
            require(n//d <= threshold <= (n+d-1)//d, ("transversal sandwich", n, d))
            if d == 2:
                require(threshold == n//2, ("three classes", n))
            if d == 3:
                require(threshold == (n+1)//3, ("four classes", n))
            if n % d == 0:
                require(threshold == n//d, ("divisible", n, d))
            for s in range(n+1):
                # Includes every factorial coefficient, not just the quadratic comparison.
                holds = all(falling(s, r)*n**(d*r) <= s**r * falling(n, r)**d
                            for r in range(2, s+1))
                require(holds == (s <= threshold), ("transversal moments", n, d, s))
                count_trans += 1
    for m in range(2, 33):
        profile = [comb(3*(m-i)-1, 2) for i in range(m)]
        for s in range(m+1):
            holds = all(falling(s, r)*profile[0]**r <= s**r*prod(profile[:r])
                        for r in range(2, s+1))
            require(holds == (s <= m//2), ("triple-block moments", m, s))
            count_blocks += 1
    print(f"PASS rank thresholds: {count_trans} transversal and {count_blocks} triple-block cases")


def main():
    check_ray(k8_laws())
    check_profile()
    check_margin()
    check_thresholds()


if __name__ == "__main__":
    main()
