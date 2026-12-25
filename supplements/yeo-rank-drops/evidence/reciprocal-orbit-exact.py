#!/usr/bin/env python3
"""Degree-free reciprocal resultants: exact rational certificate, standard library only."""
from fractions import Fraction as F
from math import gcd
from functools import lru_cache
def lsmall(x):
    t=(x-1)/(x+1)
    assert 0<=t<=F(1,3)
    s=sum(2*t**(2*j+1)/(2*j+1) for j in range(24))
    return s,s+2*t**49/(49*(1-t*t))
L2=lsmall(F(2))
@lru_cache(None)
def ln(x):
    x=F(x)
    if x<1:
        a,b=ln(1/x);return -b,-a
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    a,b=lsmall(x/(2**k));return a+k*L2[0],b+k*L2[1]
def L(x):return ln(F(x))[0]
def U(x):return ln(F(x))[1]
# Integral Gram resultant. In each open pole interval F-l*ln^+ x is strictly
# convex, diverges at finite pole boundaries and at infinity. Bisection uses
# derivative monotonicity; endpoint polynomial magnitudes bound logs.
a,c,k,l=[F(t,10000) for t in (4800,996,487,208)]
ell=F(19,25);tau=F(17,40)
def der(x,extra):return 1-(a+extra)/x-c/(x-1)-k/(x-F(1,2))-l/(x-F(1,3))
for left,right,extra in [(F(1,1000),F(1,3)-F(1,1000),0),
 (F(1,3)+F(1,1000),F(1,2)-F(1,1000),0),
 (F(1,2)+F(1,1000),F(999,1000),0),
 (F(1001,1000),F(8),ell)]:
    assert der(left,extra)<0<der(right,extra)
    for _ in range(24):
        mid=(left+right)/2
        if der(mid,extra)<0:left=mid
        else:right=mid
    q=left-1-(a+extra)*U(right)-sum(w*U(max(abs(j*left-1),abs(j*right-1)))
             for j,w in [(1,c),(2,k),(3,l)])
    assert q>F(1,1000)
    print('Gram strict minimum >1/1000, bracket',float(left),float(right))
S16lo=15-a*U(16)-c*U(15)-k*U(31)-l*U(47)
assert S16lo>F(263,20)
assert a+c+2*k+F(5,2)*l<F(3,4)
assert (ell+F(3,4))*L(2)>1
assert 2**5>5**2 # at x=2, 3x-1<=x^(5/2); x^(5/2)/(3x-1) increasing
DD=16;Tsl=DD-a-c*F(DD,DD-1)-k*F(DD,DD-F(1,2))-l*F(DD,DD-F(1,3))
assert Tsl*L(DD)>15
# r<=8/5: derivative of log((4+r)/(4+1/r)) w.r.t. log r <= value at 8/5.
r0=F(8,5)
assert r0/(4+r0)+1/(4*r0+1)<tau
assert r0*r0-1>(ell+F(3,4))*U(r0*r0)
assert 2*L2[0]*(2*r0*r0-F(3,2))-1>4*ell*L2[1]-tau
# (order, positive numerator/1000, smoothing numerator/1000)
W=[(1,25,960),(1,44,970),(4,10,995),(6,40,980),(10,19,990),
   (14,4,990),(14,8,995),(15,4,995),(22,6,995),(26,4,995)]
def mob(n):
    s=1
    for j in range(2,n+1):
        if n%j==0:
            n//=j;s=-s
            if n%j==0:return 0
    return s
def ram(n,i):return sum(d*mob(n//d) for d in range(1,n+1) if n%d==0 and i%d==0)
assert all(ram(n,0)==sum(gcd(n,i)==1 for i in range(1,n+1)) for n,_,_ in W)
B=sum(F(w*ram(n,0),1000) for n,w,r in W)
bup=sum(F(w*ram(n,0),1000)*U(F(2000,1000+r)) for n,w,r in W)
Rlo=4*ell*L2[0]-tau-B
assert Rlo>F(1225,1000)
# Fixed-point outward rounding for r^j, including (1/4)^j. For each
# coefficient use the worst endpoint absolute value. Accumulate positive
# term suprema with outward rounding at scale H. Exact analytic geometric tail.
H=10**14;K=2400
rates=[250]+[r for _,_,r in W]
lo=[H]*len(rates);hi=lo[:];total=0
for j in range(1,K+1):
    lo=[x*r//1000 for x,r in zip(lo,rates)]
    hi=[(x*r+999)//1000 for x,r in zip(hi,rates)]
    co=[1000*(-1)**(j-1)]+[-w*ram(n,j) for n,w,r in W]
    lb=sum(x*(u if x>=0 else v) for x,u,v in zip(co,lo,hi))
    ub=sum(x*(v if x>=0 else u) for x,u,v in zip(co,lo,hi))
    d=(1000*H)**2*j;num=max(abs(lb),abs(ub))**2
    total+=(num*H+d-1)//d
r=F(max(rates),1000)
tail=(1+B)**2*r**(2*(K+1))/((K+1)*(1-r*r))
Sup=F(total,H)+tail
assert Sup<F(18774,10**6)
assert bup<F(2997,10**6)
assert bup+Sup/(2*Rlo)<L2[0]/64
u0=F(3,100)
assert Rlo*u0>bup
assert (Rlo*u0-bup)**2>2*Sup*u0
assert Rlo**2*u0>Sup/2 # remainder decreasing thereafter
assert L(4)>46*u0
assert (F(33)/(2+F(1,64))-16)*5>15-S16lo
print('B =',B,'radial R > 1.225; b < .002997; Fourier squared norm < .018774')
print('uniform defect per degree <1/64; full orbit paid for log M/n >= .03 or n <= 46')
print('q33 unconditional algebraic-multiplicity criterion h>=6a, h>0')
