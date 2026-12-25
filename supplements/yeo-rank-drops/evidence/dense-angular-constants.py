from fractions import Fraction as F
from math import factorial
W=[11270,151491,11445,21121,1014]
deg=[1,1,2,3,5]; beta=F(118200,10**6); lo=F(6931,10000)
assert sum(F(a*b,10**6) for a,b in zip(W,deg))<F(26,100)
assert sum(F(2**k,factorial(k)) for k in range(6))>7
assert F(38,100)/4<beta
# log2 > .6931 from its positive atanh(1/3) series
assert sum(F(2,3**(2*i+1)*(2*i+1)) for i in range(5))>lo
assert 16-8*beta/lo>F(14635,1000)
assert (8+2*F(W[0],10**6))*lo>47*beta
assert (12+2*F(W[0],10**6))*lo>63*beta
print("Outer radius, resultant weights, general ratio and both integer corollaries verified.")
