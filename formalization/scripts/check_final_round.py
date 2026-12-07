#!/usr/bin/env python3
"""Independent rational checks for retained mass and perfect-test scores."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod
from verificar_umbrales import enumerate_partitions


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def quartic(mass):
    return [1, mass / 7, (3*mass-6)/35, (3*mass-8)/105, (mass-3)/105]


def evaluate(coefficients, x):
    value = 0
    for coefficient in reversed(coefficients):
        value = value*x + coefficient
    return value


def translate(coefficients, a):
    return [sum(coefficients[i] * comb(i, j) * a**(i-j)
                for i in range(j, len(coefficients)))
            for j in range(len(coefficients))]


def mass_certificates():
    lo, hi = Q(10788, 3313), Q(26125, 8023)
    require(hi-lo == Q(1, 26580199), "constant-mean interval")
    profile = quartic(lo) + [0]*6
    scale = 10**13
    residual = [((lo/7)**j/factorial(j) - profile[j])*scale // 1
                for j in range(2, 11)]
    first_interval = [sum(residual[j]*comb(8-j, i-j) for j in range(i+1))
                      for i in range(9)]
    require(min(first_interval) > 0, "Taylor certificate on [0,1]")
    center = Q(581, 1000)
    translated = translate(translate(residual, 1), center)
    remainder = translate(translated[2:], -center)
    square = 4_000_000_000
    require(remainder[0] > square and min(remainder) > 0 and
            4*square*translated[0] > translated[1]**2, "Taylor certificate above 1")
    for k in range(5):
        for j, value in enumerate(quartic(Q(k))):
            exact = Q(comb(k, j), prod(7-2*i for i in range(j)))
            require(value <= exact and (k < 3 or value == exact), "affine layer bound")
    activity = Q(15811, 10000)
    for mass in (hi, Q(4)):
        x = mass*activity/7
        exp_upper = sum(x**j/factorial(j) for j in range(16))
        exp_upper += x**16 / factorial(16) / (1-x/17)
        require(evaluate(quartic(mass), activity) > exp_upper, "endpoint obstruction")
    deficit = Q(66, 125)
    z = Q(34793, 20000)*deficit
    gap = (Q(23, 7)-Q(106, 105)*deficit -
           Q(78393, 25000)*(1-z/7+3*z*z/280+z**4/26880))
    require(gap == Q(2012804600250436182220961549, 546875000000000000000000000000000),
            "edge-chord margin")
    sharp_deficit = Q(74, 139)
    z0 = Q(34793, 20000) * sharp_deficit
    sharp_gap = (Q(23, 7) - Q(106, 105) * sharp_deficit
                 - Q(78393, 25000) * negative_profile(z0))
    require(sharp_gap == Q(12503006159255638783900630327,
                           2508582995520000000000000000000000), "sharp endpoint margin")
    require(Q(23, 7) > Q(78393, 25000) * (1 + 2*z0**3/1680),
            "second endpoint of affine majorant")
    x = Q(3, 2)
    exp_upper = sum(x**j/factorial(j) for j in range(10)) + x**10/factorial(10)/(1-x/11)
    require(exp_upper < Q(9, 2) and Q(3) > Q(9, 4), "uncontrolled mixture example")
    print("PASS rational mass certificates, layer bound, mixture counterexample and width 1/26580199")


def negative_profile(z):
    return 1 - z/7 + 3*z*z/280 - z**3/1680 + z**4/26880


def tuned_activity_certificate():
    u, mass = Q(21, 10), Q(346741, 100000)
    slope, cap = Q(1814272, 1000000), Q(3320117, 1000000)
    x = u / 7
    lower = sum(x**j / factorial(j) for j in range(10))
    upper = sum((4*x)**j / factorial(j) for j in range(16)) + (
        (4*x)**16 / factorial(16) / (1-4*x/17))
    require(7*(1-1/lower) > slope and upper < cap, "activity 21/10 chord constants")
    hits = [sum(Q(comb(k, j), prod(7-2*i for i in range(j)))*u**j
                for j in range(k+1)) for k in range(5)]
    intercept, decrement = Q(174701, 50000), Q(56391, 50000)
    require(all(hit >= intercept - (4-k)*decrement for k, hit in enumerate(hits)),
            "activity 21/10 affine lower bound on layers")
    deficit = 4 - mass
    z = slope * deficit
    require(intercept - decrement*deficit - cap*negative_profile(z) ==
            Q(122230010549870900826481830768486211081,
              208616256713867187500000000000000000000000000), "tuned endpoint margin")
    require(intercept > cap*(1+2*z**3/1680), "second endpoint of tuned affine majorant")
    print("PASS activity 21/10, rational exponential bounds, admissible mass <346741/100000")


def negative_activity_checks(tests, edges):
    def transform(x):
        return sum(prod(1 - x.get(e, 0) for e in f) for f in tests) / Q(len(tests))

    for z in (Q(0), Q(8, 17), Q(1), Q(3), Q(19)):
        x = {e: z/4 for e in tests[0]}
        require(transform(x) == negative_profile(z), "sharp negative profile attained")
    for scale in (Q(1, 217), Q(1, 13), Q(5, 2)):
        for offset in range(6):
            x = {e: scale * ((i*i + offset*i + 5) % 11) for i, e in enumerate(edges)}
            require(transform(x) <= negative_profile(sum(x.values())), "negative profile")
    print("PASS exact negative profile, including equality and activities above one")


def score_and_sampling_checks():
    tests = [frozenset(tuple(sorted(e)) for e in f)
             for f in enumerate_partitions(range(8), 2)]
    edges = list(combinations(range(8), 2))
    negative_activity_checks(tests, edges)
    potentials = [-3, 2, 6, 7, -2, 3, -1, 8]
    p = {e: Q((13*e[0]+7*e[1]+e[0]*e[1]) % 17-8, 11) for e in edges}
    degree = {v: sum(p[e] for e in edges if v in e) for v in range(8)}
    scores = [sum(p[e] for e in f) for f in tests]
    require(35*sum(x*x for x in scores)/105 ==
            6*sum(x*x for x in p.values())+sum(p.values())**2-
            sum(x*x for x in degree.values()), "score second moment")
    require(all(sum(potentials[i]+potentials[j] for i, j in f) == sum(potentials)
                for f in tests), "vertex-additive scores")
    lo = Q(10788, 3313)
    law = {}
    for f in tests:
        law[f] = (lo-3) / 105
        for edge in f:
            short = f-{edge}
            law[short] = law.get(short, 0)+(4-lo)/(4*105)
    require(sum(law.values()) == 1 and sum(len(f)*w for f, w in law.items()) == lo,
            "retained law mass")
    require(all(sum(w for f, w in law.items() if e in f) == lo/28 for e in edges),
            "all 28 marginal probabilities")
    for f in tests:
        histogram = [sum(w for m, w in law.items() if len(m & f) == j) for j in range(5)]
        require([sum(comb(j, k)*histogram[j] for j in range(k, 5)) for k in range(5)]
                == quartic(lo), "retention on a complete test")
    print("PASS 105 perfect tests, all 28 marginal probabilities, and exact score identities")


if __name__ == "__main__":
    mass_certificates()
    tuned_activity_certificate()
    score_and_sampling_checks()
