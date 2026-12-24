from fractions import Fraction as F
from math import factorial
x=F(1,3)
lo=2*sum(x**(2*k+1)/F(2*k+1) for k in range(9))
hi=lo+2*x**19/(19*(1-x*x))
assert F(6931,10000)<lo<hi<F(694,1000)
assert sum(F(11,10)**k/factorial(k) for k in range(7))>3
assert F(3,25)*(3*F(6931,10000)-F(11,10))>F(11,100)
assert 1-hi>F(1,4)
assert F(1,4)-F(3,25)*F(11,10)>F(11,100)
assert F(1,4)-F(6,25)>0
assert 20+15*F(111,200)==F(1133,40)
print('Exact auxiliary trace region and linear coefficient comparisons: PASS')
