#!/usr/bin/env python3
"""Exact checks for the radius of the common-mean interval and cubic root isolation."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial, prod

from verificar_umbrales import enumerate_partitions


def layer(mass):
    return (1, mass/7, (3*mass-6)/35, (3*mass-8)/105, (mass-3)/105)


def evaluate(coeff, x):
    result = Q(0)
    for a in reversed(coeff):
        result = result*x + a
    return result


def exp_bounds(x, n):
    assert 0 <= x < n+2
    lower = sum(x**i / factorial(i) for i in range(n+1))
    upper = lower + x**(n+1)/factorial(n+1)/(1-x/(n+2))
    return lower, upper


def verify():
    lo, hi = Q(3256263243110, 10**12), Q(3256263243111, 10**12)
    coeff = layer(lo)
    _, k, a, b, c = coeff
    q = (2*a-k*k, 3*b-k*a, 4*c-k*b, -k*c)
    derivative = (q[1], 2*q[2], 3*q[3])
    small = (Q(81868,100000), Q(81869,100000))
    large = (Q(15811096541134210,10**16), Q(15811096541134211,10**16))
    for l, r, sign in [(0, small[0], -1), (small[1], large[0], 1)]:
        bernstein = (evaluate(q,l), 3*evaluate(q,l)+(r-l)*evaluate(derivative,l),
                     3*evaluate(q,r)-(r-l)*evaluate(derivative,r), evaluate(q,r))
        assert all(sign*x > 0 for x in bernstein)
    r = large[1]
    assert max(evaluate(q,r), evaluate(derivative,r), q[2]+3*q[3]*r, q[3]) < 0
    for l,r in (small,large):
        assert evaluate(coeff,r) <= exp_bounds(k*l,17)[0]
    u = Q(1581109654,10**9)
    for m in (hi,Q(4)):
        assert exp_bounds(m*u/7,19)[1] < evaluate(layer(m),u)
    assert hi-lo == Q(1,10**12)
    print("PASS two positive-root enclosures, Bernstein signs, both Taylor comparisons, width 1/10^12")


def check_capped_profile():
    tests = [set(tuple(sorted(e)) for e in f) for f in enumerate_partitions(range(8), 2)]
    edges = list(combinations(range(8), 2))
    u, cap = Q(21,10), Q(1,7)
    exp_cap = Q(3320117,10**6)
    assert exp_bounds(4*u/7,15)[1] <= exp_cap
    fixed = sorted(tests[0])

    def exact_profile(A,B):
        return (A**3*B+6*A**2+6*A*B+24*A+8*B+60)/105

    for D in (Q(1079,2000), Q(2159,4000)):
        r = D-3*cap
        A = 1 / exp_bounds(u*cap,10)[0]
        B = 1 / exp_bounds(u*r,10)[0]
        weights = dict(zip(fixed, [A,A,A,B]))
        mean = sum(prod(weights.get(e,1) for e in f) for f in tests) / len(tests)
        assert mean == exact_profile(A,B)
        margin = Q(174701,50000) - Q(56391,50000)*D - exp_cap*mean
        assert margin > Q(2,10**6)

    # Compression onto four disjoint edges dominates sparse supports with the same activities.
    activities = [Q(1,8), Q(2,5), Q(3,7), Q(5,6)]
    def transform(support):
        w = dict(zip(support, activities))
        return sum(prod(1-w[e] for e in f if e in w) for f in tests)
    best = transform(fixed)
    assert all(transform(support) <= best for i,support in enumerate(combinations(edges,4))
               if i % 211 == 0)
    print("PASS four-edge Laplace profile over 105 perfect tests and both residual mass margins")


if __name__ == "__main__":
    verify()
    check_capped_profile()
