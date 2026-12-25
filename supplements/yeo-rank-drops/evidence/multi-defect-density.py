"""Pure rational certificates used in the many-chain density estimate; no external packages."""
from fractions import Fraction as F
from math import factorial
ln2lo=F(6931,10000)
atanh8=2*sum(F(1,3**(2*i+1)*(2*i+1)) for i in range(8))
assert atanh8>ln2lo
assert sum(F(1,factorial(k)) for k in range(6))>F(27,10)
xhi=F(48,31)
pref=16*(8*xhi/F(27,10)+xhi**2/F(27,10)**2)
assert pref**2<2**13
for c,p,g,hi in [(F(3),F(27,20),F(5606,1000),48),(F(3,2),F(19,20),F(5235,1000),60),(F(15,11),F(91,100),F(5192,1000),64)]:
 z=1+p/(2*(4+p))
 explow=sum(z**k/factorial(k) for k in range(15))
 ub=2/ln2lo*(c/(2*p*(4+p))+(4+p)/explow)
 assert ub<g and 4<g
 assert F(13,2)+(hi-16)*g<4*hi
 print("c",c,"p",p,"slope upper",g,"max b",hi,"remaining bit margin",4*hi-F(13,2)-(hi-16)*g)
assert F(13,2)+8*F(5606,1000)<64
print("small-reserve cap and universal rational bounds OK")
