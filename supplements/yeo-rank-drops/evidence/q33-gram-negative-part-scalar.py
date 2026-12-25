"""Exact rational proof of the Gram negative-part auxiliary."""
from fractions import Fraction as F
def ln(x):
    assert x>0
    k=0
    while x>=2: x/=2;k+=1
    while x<1: x*=2;k-=1
    def core(t):
        z=(t-1)/(t+1)
        s=sum((2*z**(2*i+1)/F(2*i+1) for i in range(24)),F(0))
        return s,s+2*z**49/(49*(1-z*z))
    l,h=core(x);a,b=core(F(2))
    return l+min(k*a,k*b), h+max(k*a,k*b)
a,b,c=F(13,10),F(18,25),F(31,20)
# For 0<x<1, convex f=g-c(1-x) tangent at x0.
x0=F(71,200)
f0=(1+c)*(x0-1)-a*ln(x0)[1]-b*ln(1-x0)[1]
slope=1+c-a/x0+b/(1-x0)
bound=f0+min(-slope*x0,slope*(1-x0))
assert bound>F(15,1000)
# For x>1, convex g has its exact global minimum at 5/2.
x1=F(5,2)
assert 1-a/x1-b/(x1-1)==0
bound2=x1-1-a*ln(x1)[1]-b*ln(x1-1)[1]
assert bound2>F(16,1000)
# High-root charge; g(x)>=x-1-(a+b)ln(x), increasing on [16,infty).
assert a+b<16
assert F(609,640)==1-c/32
print("PASS: exact scalar lower 0.015 on (0,1), 0.016 on (1,infty); reducing-kernel rank cutoff 609/640")
