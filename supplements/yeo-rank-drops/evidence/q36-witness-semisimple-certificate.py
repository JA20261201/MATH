from fractions import Fraction as F
from math import factorial
B=F(716,35); z=F(6,7)
assert (B*z**2)**7>2**27
assert (B*z**3)**14>2**51
c=F(13,106); L=F(3551,150)
def expUpper(x):
    return sum((x**i/F(factorial(i)) for i in range(21)),F(0))+x**21/F(factorial(21))/(1-x/22)
for m,target in [(3,F(158,100)),(4,F(164,100))]:
    assert expUpper(m+2*c)<L*(F(m,2)/(target-c))**m
assert F(36,16)*F(694,1000)<F(158,100)
assert F(34,16)*F(694,1000)<F(164,100)
assert 21**8<2**36
assert 73**32<2**199
assert 273**128<2**1036
assert 21**5 < 2**22
assert F(21,40)**2 < 1/z
print('Exact q36 relaxation witness, subclass thresholds and small-J comparison: PASS')
