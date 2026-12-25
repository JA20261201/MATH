"""Exact rational controls for the any-multiplicity affine volume obstruction."""
from fractions import Fraction as F
from math import factorial
ln2low=2*sum(F(1,3**(2*i+1)*(2*i+1)) for i in range(12))
c,p=1,F(39,50)
u=1+p/(2*(4+p))
E=sum(u**j/factorial(j) for j in range(14))
G=F(633,125)
assert 2/ln2low*(1/(2*p*(4+p))+(4+p)/E)<G
d0=G*ln2low-F(1,14)-F(1,16)
assert 256**4<2**25*d0**4
linear=16*G-F(25,4)
assert linear==F(37387,500)
assert linear/(16*G-64)==F(5341,1216)
assert linear/(G-4)==F(5341,76)
print("G<633/125, 256/d0 < 2^(25/4); 32000H<2532R−37387ℓ; 1216H>5341ℓ; 76R>5341ℓ")
