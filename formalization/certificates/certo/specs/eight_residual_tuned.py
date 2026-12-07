"""Farkas margin for the residual exponential chord at activity 25/12."""
import z3
from certo import Spec


def spec():
    d = z3.Real("D")
    q = z3.Q
    lo, hi = q(2159, 4000), q(539759, 10**6)
    t = (d-lo)/(hi-lo)
    unit = q(742584175081, 10**12)
    residual = (1-t)*q(793245894712, 10**12) + t*q(793231021491, 10**12)
    upper = q(3288646856893, 10**12)*(unit**3*residual + 6*unit**2
        + 6*unit*residual + 24*unit + 8*residual + 60)/105
    lower = q(1505981, 435456) - q(482225, 435456)*d
    result = Spec()
    result.assume("deficit_cap", d <= hi)
    result.claim(z3.simplify(lower-upper >= q(4, 10**7), som=True))
    return result
