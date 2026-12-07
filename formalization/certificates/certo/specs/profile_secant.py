import z3
from certo import Spec

def spec():
    s, i, b0, b1, bi = z3.Reals('s i b0 b1 bi')
    ans = Spec()
    ans.assume('rank_nonneg', s >= 0)
    ans.assume('step_nonneg', i >= 0)
    ans.assume('first_order_threshold', s * (b0-b1) <= b0)
    ans.assume('secant_from_discrete_convexity', b0 - bi <= i * (b0-b1))
    ans.claim((s-i)*b0 <= s*bi)
    return ans
