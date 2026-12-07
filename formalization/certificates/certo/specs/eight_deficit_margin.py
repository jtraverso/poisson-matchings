"""Exact K8 deficit margin after replacing the squared deficit by its chord."""
import z3
from certo import Spec


def spec():
    deficit, square = z3.Reals("D Q")
    rat = z3.Q
    cap = rat(99, 200)
    test_lower = rat(271, 112) - rat(309, 560) * deficit
    test_upper = rat(28289, 12005) * (
        1 - rat(3, 14) * deficit + rat(9, 280) * (square + rat(4, 7) * deficit)
    )
    result = Spec()
    result.assume("deficit_cap", deficit <= cap)
    result.assume("square_chord", square <= cap * deficit)
    result.claim(test_lower - test_upper >= rat(38945493, 941192000000))
    return result
