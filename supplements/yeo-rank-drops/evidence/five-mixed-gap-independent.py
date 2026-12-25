"""Independent: enumerate first by glue and radical, deriving w_lo,w_hi and j_lo,j_hi."""
from math import isqrt
from fractions import Fraction as F
from functools import lru_cache
# No implementation or constants imported from the other checker.
# ln(x) = 2^k ln(x^(1/2^k)); lower using rational downward square roots.
A=10**12
@lru_cache(None)
def low(n):
    x=n*A
    for i in range(6):
        x=isqrt(x*A)
    t=F(x-A,x+A)
    return 128*(t+t**3/3+t**5/5)
facets=[(F('13.144298219'),F('.579930'),F('.604')),(F('13.14596943'),F('.562'),F('.730'))]
def ceiling(x):return -((-x.numerator)//x.denominator)
def test(Voff,min_alpha):
    found=[]
    # w<=75 uniformly, L<=11 by middle; every c<=w because a strong block has no zero column.
    assert 5*facets[0][0]+facets[0][1]*low(4**12)>75
    for L in range(12):
      for c in range(76):
        P=(c+1)**2*4**L
        lower_w=max(ceiling(5*f+a*low(P)+2*d*min_alpha*low(2)) for f,a,d in facets)
        upper_w=min((L+138+Voff)//2,(148+Voff)//2)
        for w in range(max(c,lower_w),upper_w+1):
          jlo=max(1,c-((148+Voff)//2-w))
          jhi=min(L+c-5,L+2*c-10)
          found.extend((w,c,j,L) for j in range(jlo,jhi+1))
    return sorted(found)
assert test(2,2)==[(70,6,1,0)] and test(-1,1)==[] and test(-2,0)==[(68,6,1,0)]
print("PASS independently ordered exact fifth-nullity scalar sieve, 3 valuation classes")
