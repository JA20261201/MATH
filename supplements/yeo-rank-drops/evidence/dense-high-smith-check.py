"""Exact rational controls. No floating logarithms in the proof."""
def side(p,q):
    # Determine sign of (p/q) log2(16+80q/p) - 68 exactly.
    return (16*p+80*q)**p - ((1<<(68*q))*p**p)
assert side(46,3)<0<side(25,1)
from fractions import Fraction as F
def ln_approx(x):
    y=(x-1)/(x+1)
    n=30
    f=sum((2*y**(2*i+1)/(2*i+1) for i in range(n)),F(0))
    return f,f+2*y**(2*n+1)/((2*n+1)*(1-y*y))
L,U=ln_approx(F(2))
for p,sign in [(1543779,-1),(1543781,1)]:
    x=F(p,100000); a,b=ln_approx((16+80/x)/16)
    # (4x-68)ln2 + x ln[(16+80/x)/16] ; coefficient negative
    assert 4*x<68
    if sign<0:assert (4*x-68)*L+x*b<0
    else:assert (4*x-68)*U+x*a>0
print("x0 between 15.43779 and 15.43781; x0>46/3, x0<25.")
