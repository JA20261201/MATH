"""Independent rational interval, writing the distinguished directional budget as three separate factors."""
from fractions import Fraction as F
from math import isqrt
def sqrt_ceil(x):
    n=x.numerator;d=x.denominator; scale=10**7
    a=isqrt(n*scale**2//d)+1
    assert a*a*d>=n*scale**2
    return F(a,scale)
def upper(R,r):
    D=R-16
    if r==1:return R*R*D
    n=r-1
    Had=4*sqrt_ceil(F(D,n))+sqrt_ceil(F(R*D))/n
    if R>=16*r:return R*D*Had**(2*n)*F(R,r)**r
    top=16*F(D,n)**n
    q=2*n
    # In y=v/D the maxima of y(1−y)^q and y²(1−y)^q.
    best1=F(1,q+1)*F(q,q+1)**q
    best2=F(2,q+2)**2*F(q,q+2)**q
    return D*(16*best1+D*best2)*top*Had**q
for H,R,expected in [(3,46,163),(3,47,168),(4,61,239),(4,62,244),(4,63,249),(5,76,315),(5,77,320),(5,78,325),(5,79,330)]:
    mx=max(upper(R,r) for r in range(1,5*R))
    b=mx.numerator.bit_length()-mx.denominator.bit_length()
    while (1<<b)<=mx:b+=1
    assert (1<<(b-1))<=mx<(1<<b) and b==expected
    print(H,R,'independent upward-rational exponent',b,'target',64*H)
