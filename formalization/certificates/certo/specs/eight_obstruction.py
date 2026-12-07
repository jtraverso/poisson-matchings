import z3
from certo import Spec

def spec():
    b = z3.Real('b')
    ans = Spec()
    ans.assume('second_factorial_by_partition_count', 35*b >= 12)
    ans.claim(b - z3.Q(4,7)**2 >= z3.Q(4,245))
    return ans
