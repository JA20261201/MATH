from fractions import Fraction as F
from math import factorial
slo,shi=F(2651,1000),F(2652,1000)
assert 0 < slo < shi
assert (4*slo-7)**2 < 13 < (4*shi-7)**2
Khi=shi*shi-shi+1
assert Khi==F(5381104,1000000)
c=F(27,100)
a=4*(slo-2-c)
assert a==F(381,250)
assert sum(a**j/factorial(j) for j in range(9)) > (4*Khi/15)**4*Khi/5
assert 2*F(2,3)-1>c
print('Exact stronger cyclotomic trace comparisons: PASS')
