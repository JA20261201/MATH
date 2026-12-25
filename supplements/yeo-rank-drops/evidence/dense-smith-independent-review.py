"""Bound the dense-Smith critical x without transcendental arithmetic.
x log2(16+80/x) ? 68 at rational x=p/q iff (16p+80q)^p ? 2^(68q) p^p.
Monotonicity on x>0 from ln(16+y)-y/(16+y)>ln16-1>0."""
from fractions import Fraction as Q
def cmp(p,q):
 left=(16*p+80*q)**p
 right=(p**p)<<(68*q)
 return (left>right)-(left<right)
# Complete exact interval width 1/1000.
assert cmp(15437,1000)<0 and cmp(15438,1000)>0
assert 3*(Q(15437,1000)-1)>43
assert Q(15438,1000)<25
print("15.437 < x* < 15.438; 3(x*−1)>43 and x*<25 (exact integer powers).")
