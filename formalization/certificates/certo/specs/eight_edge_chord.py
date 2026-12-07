"""Exact Farkas margin for the edgewise exponential comparison on K8."""
import z3
from certo import Spec


def spec():
    deficit, square, fourth = z3.Reals("D Q R")
    rat = z3.Q
    cap = rat(66, 125)
    slope = rat(34793, 20000)
    z = slope * deficit
    z_max = slope * cap
    lower = rat(23, 7) - rat(106, 105) * deficit
    upper = rat(78393, 25000) * (
        1 - z / 7 + rat(3, 280) * square + fourth / 26880
    )
    margin = rat(2012804600250436182220961549, 546875000000000000000000000000000)
    result = Spec()
    result.assume("deficit_cap", deficit <= cap)
    result.assume("square_chord", square <= z_max * z)
    result.assume("fourth_chord", fourth <= z_max**3 * z)
    result.claim(lower - upper >= margin)
    return result
