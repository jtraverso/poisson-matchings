import z3
from certo import Spec

def spec():
    n, s = z3.Reals("n s")
    ans = Spec()
    ans.assume("at_least_two_vertices_per_class", n >= 2)
    ans.assume("integer_threshold_failure", 2*s >= n+1)
    ans.claim(2*((s-1)*n*n - s*(n-1)*(n-1)) >= n-1)
    return ans
