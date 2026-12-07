"""Exact low-branch endpoint margin for the two-secant K8 deficit bound."""
import z3
from certo import Spec


def spec():
    deficit = z3.Real("D")
    q = z3.Q
    cap = q(1, 7)
    limit = q(1079, 2000)

    def activity(d):
        return q(1814272, 1000000)*d + q(587, 10000) * (d - 3*cap)

    s = activity(deficit)
    endpoint = activity(limit)
    lower = q(174701, 50000) - q(56391, 50000)*deficit
    affine_upper = q(3320117, 1000000) * (
        1 - s/7 + 3*endpoint*s/280 - (3*endpoint**2*s - 2*endpoint**3)/1680
        + endpoint**3*s/26880
    )
    margin = q(24656142863121045857411910533625764220545641,
               1344560000000000000000000000000000000000000000000)
    result = Spec()
    result.assume("deficit_cap", deficit <= limit)
    result.claim(lower - affine_upper >= margin)
    return result
