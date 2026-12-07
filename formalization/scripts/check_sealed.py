#!/usr/bin/env python3
"""Independent rational checks of contact, forcing an edge and the K8 mass obstructions."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from check_closure import evaluate, exp_bounds, layer
from verificar_umbrales import enumerate_partitions


def cubic(mass, t):
    _, k, a, b, c = layer(mass)
    return evaluate((2*a-k*k, 3*b-k*a, 4*c-k*b, -k*c), t)


def check_contact():
    masses = Q(3256263243110, 10**12), Q(3256263243111, 10**12)
    small = Q(81868, 10**5), Q(81869, 10**5)
    contact = Q(1581109654113, 10**12), Q(1581109654177, 10**12)
    lo, hi = masses
    assert contact[1] - contact[0] == Q(64, 10**12)

    # At fixed activity Q is quadratic in the mass. Bound its sign on the
    # full interval via the Bernstein coefficients, including both endpoints.
    # The cubic's three sign changes exhaust its roots. At the larger positive
    # root Q goes from + to -, hence the exponential ratio has a local maximum.
    for t, sign in zip((-1, 0, *small, *contact), (1, -1, -1, 1, 1, -1)):
        left, mid, right = (cubic(m, t) for m in (lo, (lo+hi)/2, hi))
        assert all(sign*b > 0 for b in (left, 2*mid-(left+right)/2, right))
    # Coefficients of the quartic increase in the mass and are nonnegative.
    assert evaluate(layer(hi), small[1]) < exp_bounds(lo*small[0]/7, 14)[0]

    for mass in masses:
        # Refine the positive-to-negative root independently at each mass.
        a, b = contact
        for _ in range(32):
            t = (a+b)/2
            if cubic(mass, t) > 0:
                a = t
            else:
                b = t
        assert cubic(mass, a) > 0 > cubic(mass, b)
        if mass == lo:
            assert exp_bounds(mass*a/7, 20)[0] - evaluate(layer(mass), b) > Q(1, 10**13)
        else:
            assert evaluate(layer(mass), a) - exp_bounds(mass*b/7, 20)[1] > Q(4, 10**14)
    print("PASS contact: 18 Bernstein coefficients, 3 root intervals, "
          "strict small-root comparison, 64 rational bisections, "
          "opposite large-root comparisons at the 2 mass endpoints")


def force_edge(matching, edge):
    if edge in matching:
        return matching
    u, v = edge
    first = next(e for e in matching if u in e)
    second = next(e for e in matching if v in e)
    other = tuple(sorted((set(first) | set(second)) - {u, v}))
    return matching.difference((first, second)).union((edge, other))


def check_switch():
    maps = fibers = laws = 0
    for n in (2, 4, 6, 8):
        matchings = {frozenset(parts) for parts in enumerate_partitions(range(n), 2)}
        for edge in combinations(range(n), 2):
            counts = Counter()
            conditioned = {matching for matching in matchings if edge in matching}
            for matching in matchings:
                target = force_edge(matching, edge)
                assert target in conditioned
                # Exactly two edges are replaced unless the switch fixes its input.
                changes = 0 if edge in matching else 2
                assert len(target-matching) == len(matching-target) == changes
                counts[target] += 1
                maps += 1
            assert set(counts) == conditioned
            for multiplicity in counts.values():
                assert multiplicity == n-1
                assert Q(multiplicity, len(matchings)) == Q(1, len(conditioned))
                fibers += 1
            laws += 1
    print(f"PASS switch: {laws} forced-edge laws on n=2,4,6,8, "
          f"{maps} switch images, {fibers} conditioned fibers")


def check_residual_tuning():
    activity, cap = Q(25, 12), Q(1, 7)
    intercept = 1 + 4*activity/7 + 6*activity**2/35 + 4*activity**3/105 + activity**4/105
    decrease = activity/7 + 3*activity**2/35 + 3*activity**3/105 + activity**4/105
    amplitude = Q(742584175081, 10**12)
    factor = Q(3288646856893, 10**12)
    assert 1/exp_bounds(activity*cap, 14)[0] <= amplitude
    assert exp_bounds(activity*4*cap, 20)[1] <= factor
    tests = list(enumerate_partitions(range(8), 2))
    for deficit, residual in [(Q(2159, 4000), Q(793245894712, 10**12)),
                              (Q(539759, 10**6), Q(793231021491, 10**12))]:
        assert 1/exp_bounds(activity*(deficit-3*cap), 14)[0] <= residual
        weights = dict(zip(tests[0], [amplitude]*3 + [residual]))
        profile = sum(prod(weights.get(edge, 1) for edge in test) for test in tests)/len(tests)
        assert profile == (amplitude**3*residual + 6*amplitude**2 + 6*amplitude*residual
                           + 24*amplitude + 8*residual + 60)/105
        assert intercept - decrease*deficit - factor*profile > Q(4, 10**7)
    print("PASS residual: activity 25/12, 2 rational endpoints, "
          "210 perfect-test evaluations, both margins exceed 4/10^7")


def check_exterior_mass():
    perfects = [frozenset(f) for f in enumerate_partitions(range(8), 2)]
    standard = frozenset((i, i+1) for i in range(0, 8, 2))
    classes = {1: [], 2: []}
    for test in perfects:
        if standard.isdisjoint(test):
            distinct_pairs = {b//2 for a, b in test if a < 2}
            classes[len(distinct_pairs)].append(test)
    short, long = classes[1], classes[2]
    assert (len(short), len(long)) == (12, 48)
    for e in combinations(range(8), 2):
        assert sum(e in f for f in short) == (0 if e in standard else 2)
        assert sum(e in f for f in long) == (0 if e in standard else 8)
    partials = {frozenset(m) for f in perfects for k in range(5) for m in combinations(f, k)}
    assert len(partials) == 764
    for m in partials:
        lhs = 525 + 537*len(m-standard)
        rhs = 27*sum(2**len(f&m) for f in long) + sum(4**len(f&m) for f in short)
        assert lhs <= rhs
    long_slope, short_slope = Q(13489, 10000), Q(79674, 10000)
    for activity, slope in [(1, long_slope), (3, short_slope)]:
        assert exp_bounds(activity*Q(4, 7), 20)[1] <= 1+Q(4, 7)*slope
    mass_cap = (27*48+12-525)/(537-27*8*long_slope-2*short_slope)
    assert mass_cap == Q(652500, 191419)
    assert Q(24, 7)-mass_cap == Q(26556, 1339933)
    print("PASS exterior: 764 partial matchings, 12+48 perfect tests, 28 edge incidences, "
          "exact exterior bound 652500/191419")


def check_stability_circuits():
    """Check the signed-circuit construction in the accompanying mathematical ledger."""
    def alternating(cycle):
        assert len(set(cycle)) == len(cycle) and len(cycle) % 2 == 0
        return {tuple(sorted((u, cycle[(i+1) % len(cycle)]))): (-1)**i
                for i, u in enumerate(cycle)}

    checks = 0
    for n in (6, 8, 10):
        for a in range(3, n, 2):
            for b in range(3, n, 2):
                for k in range(n-a-b+2):
                    # The cycles meet at a vertex for k=0, or have a k-edge path between them.
                    left = list(range(a))
                    path = [0] + list(range(a, a+k))
                    right = [path[-1]] + list(range(a+k, a+k+b-1))
                    for i in range(1, a):
                        for j in range(1, b):
                            left_arcs = [left[:i+1][::-1], left[i:]+[left[0]]]
                            right_arcs = [right[:j+1], [right[0]]+right[j:][::-1]]
                            circuits = []
                            for first in left_arcs:
                                for last in right_arcs:
                                    cycle = first+path[1:]+last[1:]
                                    if len(cycle) % 2 == 0:
                                        circuits.append(alternating(cycle))
                            assert len(circuits) == 2
                            c, d = circuits
                            chord = tuple(sorted((left[i], right[j])))
                            z = {e: c.get(e, 0)-c[chord]*d[chord]*d.get(e, 0)
                                 for e in c.keys() | d.keys()}
                            assert z[chord] == 0 and sum(map(abs, z.values())) == a+b+2*k
                            assert all(sum(v for e, v in z.items() if u in e) == 0
                                       for u in range(n))
                            checks += 1
    print(f"PASS stability ledger: {checks} signed two-cycle decompositions at n=6,8,10")


if __name__ == "__main__":
    check_contact()
    check_switch()
    check_residual_tuning()
    check_exterior_mass()
    check_stability_circuits()
