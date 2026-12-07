#!/usr/bin/env python3
"""Enclose the certified K8 common-mean optimum and contact with rational arithmetic."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction as R
from math import factorial


class Interval:
    """Closed rational interval. Only constant division is needed."""
    def __init__(self, lo, hi=None):
        self.lo = R(lo)
        self.hi = self.lo if hi is None else R(hi)
        assert self.lo <= self.hi

    @staticmethod
    def lift(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = self.lift(other)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.lift(other))

    def __rsub__(self, other):
        return self.lift(other) - self

    def __mul__(self, other):
        other = self.lift(other)
        vals = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(vals), max(vals))

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * (R(1)/n)

    def reciprocal_positive(self):
        assert self.lo > 0
        return Interval(1/self.hi, 1/self.lo)

    def abs_max(self):
        return max(abs(self.lo), abs(self.hi))


def exp_at(x, degree):
    # Taylor lower bound and geometric upper bound on its positive remainder.
    assert 0 <= x <= 1
    term = total = R(1)
    for i in range(1, degree+1):
        term = term*x/i
        total += term
    tail = term*x/(degree+1)/(1-x/(degree+2))
    return Interval(total, total+tail)


def exp_interval(x, degree):
    return Interval(exp_at(x.lo, degree).lo, exp_at(x.hi, degree).hi)


def evaluate(m, t, degree):
    """F=(H-exp,Q) and its Jacobian. Q=(H_t-(m/7)H)/t as a polynomial."""
    k, a, b, c = m/7, (3*m-6)/35, (3*m-8)/105, (m-3)/105
    dk, da, db, dc = R(1,7), R(3,35), R(3,105), R(1,105)
    H = 1+t*(k+t*(a+t*(b+t*c)))
    dmH = t*(dk+t*(da+t*(db+t*dc)))
    dtH = k+t*(2*a+t*(3*b+t*4*c))
    E = exp_interval(k*t, degree)
    q0,q1,q2,q3 = 2*a-k*k, 3*b-k*a, 4*c-k*b, -k*c
    dm0,dm1 = 2*da-2*k*dk, 3*db-dk*a-k*da
    dm2,dm3 = 4*dc-dk*b-k*db, -dk*c-k*dc
    Q = q0+t*(q1+t*(q2+t*q3))
    dmQ = dm0+t*(dm1+t*(dm2+t*dm3))
    dtQ = q1+t*(2*q2+t*3*q3)
    return (H-E,Q), (dmH-t*E/7, dtH-k*E, dmQ, dtQ)


def check_scalar_branch():
    # On these wider rectangles the quadratic root m(t) is the smaller root.
    m = Interval("3.256", "3.257")
    t = Interval("1.581", "1.582")

    def coefficients(x):
        return ((x+3)*x+9)*x+15, 3*(((x+12)*x+27)*x+42), 84*((x+2)*x+3)

    def polynomial(y, x):
        u, v, z = coefficients(x)
        return u*y*y-v*y+z

    u, v, _ = coefficients(t)
    pm = 2*u*m-v
    pt = (3*t*t+6*t+9)*m*m-3*(3*t*t+24*t+27)*m+168*(t+1)
    assert pm.hi < -90 and pt.lo > R(9,10)
    assert polynomial(m.lo, t.lo) > 0 > polynomial(m.hi, t.hi)
    gap = ((3-m)*t+15-3*m)*t*t + (39-9*m)*t+63-15*m
    assert gap.lo > 40   # 735*(H_m' - t H/7)/t², where H_m' differentiates in m
    # Implicit differentiation of P(m(t),t)=0.
    inverse_pm = (-pm).reciprocal_positive()
    mt = pt*inverse_pm
    ptt = (6*t+6)*m*m-3*(6*t+24)*m+168
    pmt = 2*((3*t+6)*t+9)*m-3*((3*t+24)*t+27)
    mtt = (ptt+2*pmt*mt+2*u*mt*mt)*inverse_pm
    # D=partial_m H-(t/7)H. R'=exp(-mt/7)*m'(t)*D on the stationary curve.
    gap_t = (3*(3-m)*t+2*(15-3*m))*t+39-9*m
    D = t*t*gap/735
    Dprime = (2*t*gap+t*t*(gap_t-u*mt))/735
    E = exp_interval(m*t/7, 14).reciprocal_positive()
    Rp = E*mt*D
    Rpp = E*(mtt*D+mt*(Dprime-(m+t*mt)*D/7))
    assert 0 < mt.lo <= mt.hi < R(1,40)
    assert Rp.lo > 0 and Rpp.lo > 0
    assert Rpp.hi < 8*Rp.lo
    print("PASS scalar Newton on [1.581,1.582]: increasing convex profile, "
          "quadratic error factor < 4, mass slope < 1/40")


def trial_center(digits):
    # The analytical iteration starts at the fixed rational 791/500.
    # Decimal approximations propose a center, validated independently by exact intervals.
    with localcontext() as context:
        context.prec = digits
        t = Decimal("1.582")
        for n in range(digits.bit_length()+2):
            u = ((t+3)*t+9)*t+15
            v = 3*(((t+12)*t+27)*t+42)
            w = 84*((t+2)*t+3)
            # Rationalized smaller root of u*m²-v*m+w=0.
            m = 2*w/(v+(v*v-4*u*w).sqrt())
            pt = ((3*t+6)*t+9)*m*m-3*((3*t+24)*t+27)*m+168*(t+1)
            mt = pt/(v-2*u*m)
            H = 1+t*(m*u-t*((3*t+8)*t+18))/105
            D = t*u/105-t*H/7
            E = (-m*t/7).exp()
            next_t = t+(1-E*H)/(E*mt*D)
            if next_t == t or n == digits.bit_length()+1:
                return R(m), R(t)
            t = next_t


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=105, help="decimal places to enclose")
    places = parser.parse_args().digits
    if places < 1:
        parser.error("--digits must be positive")
    check_scalar_branch()
    # Existence inside this box follows from the two theorems linked in README.md.
    mass_box = Interval("3.256263243110", "3.256263243111")
    time_box = Interval("1.581109654113", "1.581109654177")
    # T(x)=x-A*F(x), A=((7,0),(443,-506)). On this box L bounds ||I-A*JF||∞.
    _, (a,b,c,d) = evaluate(mass_box, time_box, 18)
    L = max((1-7*a).abs_max()+(7*b).abs_max(),
            (443*a-506*c).abs_max()+(1-443*b+506*d).abs_max())
    assert L < R(1,10)
    print("PASS uniqueness on the Lean box: infinity norm of I-A*JF < 1/10")
    guard = 24
    scale = 10**places
    while True:
        precision = max(40, places+guard)
        mass, time = trial_center(precision)
        assert mass_box.lo <= mass <= mass_box.hi and time_box.lo <= time <= time_box.hi
        degree = 1
        while factorial(degree+1) < 2*10**precision:
            degree += 1
        (f,g), _ = evaluate(Interval(mass), Interval(time), degree)
        residual = max((7*f).abs_max(), (443*f-506*g).abs_max())
        # A known zero x satisfies ||x-x0|| <= L||x-x0|| + ||A*F(x0)||.
        error = residual/(1-L)
        cells = [center*scale // 1 for center in (mass, time)]
        if all(R(i,scale) < center-error <= center+error < R(i+1,scale)
               for i, center in zip(cells, (mass, time))):
            break
        guard *= 2
    for name, i in zip(("theta", "t"), cells):
        print(f"{i}/10^{places} < {name} < {i+1}/10^{places}")


if __name__ == "__main__":
    main()
