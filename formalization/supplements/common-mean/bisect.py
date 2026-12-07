#!/usr/bin/env python3
"""Enclose the optimal K8 common-test-mean mass by exact rational bisection."""
import argparse
from fractions import Fraction

from verify import exp_at


# The starting mass interval and the isolation interval for its outer stationary
# point are certified in Poisson.NoteBisection. All constants below are exact.
MASS_INTERVAL = (Fraction("3.256263243110"), Fraction("3.256263243111"))
ACTIVITY_INTERVAL = (Fraction("1.581109654113"), Fraction("1.581109654177"))


def outer_test(mass):
    """Decide H(t) < exp(mass*t/7) at the isolated stationary point."""
    k = mass / 7
    a = (3 * mass - 6) / 35
    b = (3 * mass - 8) / 105
    c = (mass - 3) / 105

    def hitting(t):
        return 1 + t * (k + t * (a + t * (b + t * c)))

    def stationary(t):
        return (2 * a - k * k) + t * (
            (3 * b - k * a) + t * ((4 * c - k * b) - t * k * c)
        )

    left, right = ACTIVITY_INTERVAL
    assert stationary(left) > 0 > stationary(right)
    degree = 20
    while True:
        # Both the hitting polynomial and exponential increase in t on this
        # interval. exp_at returns the exact rational Taylor bounds from verify.py.
        if hitting(right) < exp_at(k * left, degree).lo:
            return True
        if hitting(left) > exp_at(k * right, degree).hi:
            return False

        # The trial mass is rational and positive, and the root is positive
        # algebraic. Hermite--Lindemann rules out equality, so these enclosing
        # intervals eventually separate as both root and exponential are refined.
        for _ in range(3):
            middle = (left + right) / 2
            sign = stationary(middle)
            if sign > 0:
                left = middle
            elif sign < 0:
                right = middle
            else:
                left = right = middle
                break
        degree += 2


def mass_bracket(steps):
    """Return rational endpoints separated by exactly 10**(-12) * 2**(-steps)."""
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    lower, upper = MASS_INTERVAL
    for _ in range(steps):
        midpoint = (lower + upper) / 2
        if outer_test(midpoint):
            lower = midpoint
        else:
            upper = midpoint
    return lower, upper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=25, help="number of bisections (default: 25)")
    args = parser.parse_args()
    if args.steps < 0:
        parser.error("--steps must be nonnegative")
    lower, upper = mass_bracket(args.steps)
    print(f"lower = {lower}")
    print(f"upper = {upper}")
    print(f"width = {upper-lower}")


if __name__ == "__main__":
    main()
