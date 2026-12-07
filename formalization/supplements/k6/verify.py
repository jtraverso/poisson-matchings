"""Exact certificate for the positive contact on K6. Run with Python 3.8+."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, prod


def require(test, message):
    if not test:
        raise ValueError(message)


def sign(value):
    return (value > 0) - (value < 0)


def profile(m, t):
    return 1 + t * (m / 5 + t * ((2 * m - 3) / 15 + t * (m - 2) / 15))


def stationary(m, t):
    """75 (H'_m(t) - (m/5) H_m(t)) / t, continued at zero."""
    constant = 20 * m - 30 - 3 * m**2
    linear = 18 * m - 30 - 2 * m**2
    return constant + t * (linear - t * m * (m - 2))


def certify_stationary_sign(lo, hi, t, expected):
    """Q_m(t) is quadratic in m. Its three Bernstein coefficients suffice."""
    left = stationary(lo, t)
    right = stationary(hi, t)
    middle = 2 * stationary((lo + hi) / 2, t) - (left + right) / 2
    require(all(sign(v) == expected for v in (left, middle, right)),
            f"stationary sign at t={t}")


def larger_root(m, steps=160):
    """The global shape certificate below puts the larger root in (1/2,3/5)."""
    lo, hi = F(1, 2), F(3, 5)
    require(stationary(m, lo) > 0 > stationary(m, hi), "larger-root bracket")
    for _ in range(steps):
        mid = (lo + hi) / 2
        value = stationary(m, mid)
        if value == 0:
            return mid, mid
        if value > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def exp_bounds(x, degree=42):
    """Sum through degree N; bound the tail by a geometric series."""
    require(0 <= x < degree + 2, "exponential argument outside tail bound")
    term = F(1)
    total = term
    for j in range(1, degree + 1):
        term = term * x / j
        total += term
    omitted = term * x / (degree + 1)
    return total, total + omitted / (1 - x / (degree + 2))


def certify_peak_side(m, expected):
    lo, hi = larger_root(m)
    # H_m(t) and exp(mt/5) increase on this interval.
    if expected < 0:
        margin = exp_bounds(m * lo / 5)[0] - profile(m, hi)
    else:
        margin = profile(m, lo) - exp_bounds(m * hi / 5)[1]
    require(margin > F(1, 10**40), "strict comparison at the positive peak")


def check_hit_coefficients():
    """Independent enumeration of the coefficients used for both directions."""
    edges = list(combinations(range(6), 2))
    matchings = []
    for size in range(4):
        for candidate in combinations(edges, size):
            if len({v for edge in candidate for v in edge}) == 2 * size:
                matchings.append(frozenset(candidate))
    perfect = [m for m in matchings if len(m) == 3]
    require(len(matchings) == 76 and len(perfect) == 15, "K6 enumeration")
    for m in matchings:
        for j in range(4):
            observed = F(sum(comb(len(m & f), j) for f in perfect), 15)
            denom = prod(5 - 2 * i for i in range(j))
            require(observed == F(comb(len(m), j), denom), "binomial hit count")
    print("Hit coefficients agree for all 76 matchings and all four degrees.")


def decimal_endpoint(value, digits):
    units = value * (10**digits)
    require(units.denominator == 1, "endpoint is not on the specified grid")
    integer, fraction = divmod(units.numerator, 10**digits)
    return f"{integer}.{fraction:0{digits}d}"


def print_interval(name, lo, hi, digits):
    print(f"{decimal_endpoint(lo, digits)} < {name} < {decimal_endpoint(hi, digits)}")


def main():
    check_hit_coefficients()
    lo, hi = F("2.264"), F("2.265")
    for t, expected in ((F(0), -1), (F(1, 2), 1), (F(3, 5), -1)):
        certify_stationary_sign(lo, hi, t, expected)
    # Q has negative leading coefficient; these signs locate both roots
    # uniformly in m. The second root is the only positive local maximum.
    print("Stationary quadratic has signs (-,+,-) at (0,1/2,3/5) throughout [2.264,2.265].")

    mass_lo = F("2.264506882751159879826397660778600671")
    mass_hi = mass_lo + F(1, 10**36)
    require(lo < mass_lo < mass_hi < hi, "mass bounds outside sign interval")
    for m, expected in [(mass_lo, -1), (mass_hi, 1)]:
        certify_peak_side(m, expected)
    print("Both endpoint comparisons have a certified rational margin greater than 10^(-40).")
    print_interval("theta_3", mass_lo, mass_hi, 36)

    t_lo = F("0.567078289836022917756530768538")
    t_hi = t_lo + F(1, 10**30)
    require(F(1, 2) < t_lo < t_hi < F(3, 5), "wrong root")
    certify_stationary_sign(mass_lo, mass_hi, t_lo, 1)
    certify_stationary_sign(mass_lo, mass_hi, t_hi, -1)
    print_interval("t_*", t_lo, t_hi, 30)

    # The smaller root of Q_m(0)=0 is (10-sqrt(10))/3.
    quad_lo = F("2.279240779943873556000368818522")
    quad_hi = quad_lo + F(1, 10**30)
    require(mass_hi < quad_lo < quad_hi < 3, "quadratic comparison order")
    require(stationary(quad_lo, F(0)) < 0 < stationary(quad_hi, F(0)),
            "quadratic bound bracket")
    print_interval("quadratic_bound", quad_lo, quad_hi, 30)


if __name__ == "__main__":
    main()
