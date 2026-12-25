#!/usr/bin/env python3
"""Exact upper certificates on three circles for an integer auxiliary-product polynomial."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,prod
# P_i ascending in z; the last four are 1-z, Phi6, Phi4, Phi10.
polys=[[4,1],[1,-1],[1,-1,1],[1,0,1],[1,-1,1,-1,1]]
weights=[288,48,24,9,8]
T=[[1],[0,1],[-1,0,2],[0,-3,0,4],[1,0,-8,0,8]]
def angular(p,r):
    # |P(re^{it})|^2 as a polynomial in y=cos(t).
    n=len(p);c=[F(0)]*n
    for i in range(n):
        c[0]+=p[i]**2*r**(2*i)
        for j in range(i):
            for k,t in enumerate(T[i-j]):
                c[k]+=2*p[i]*p[j]*r**(i+j)*t
    return c
def boxmax(c,mid,half):
    # Exact Taylor coefficients around mid. Triangle inequality on the dyadic box.
    v=[sum(c[j]*comb(j,k)*mid**(j-k) for j in range(k,len(c))) for k in range(len(c))]
    return v[0]+sum(abs(v[k])*half**k for k in range(1,len(v)))
def proof(r,K):
    C=[angular(p,r) for p in polys]
    stack=[(F(0),F(1),0)];leaves=depth=0
    while stack:
        mid,half,h=stack.pop()
        U=[boxmax(c,mid,half) for c in C]
        assert all(z>=0 for z in U)
        # Compare positive rationals by exact cross multiplication.
        if prod(z.numerator**n for z,n in zip(U,weights))<= (1<<K)*prod(z.denominator**n for z,n in zip(U,weights)):
            leaves+=1;depth=max(depth,h);continue
        assert h<25,(r,mid,half,K)
        half/=2
        stack += [(mid-half,half,h+1),(mid+half,half,h+1)]
    print('verified circle',r,'K/576',K,'dyadic leaves',leaves,'max depth',depth)
for r,K in [(F(1),1194),(F(4,3),1360),(F(2),1670)]:proof(r,K)

# Rational logarithmic comparisons for the radial interpolation, using the same
# 24-term positive atanh expansion and geometric upper tail as the Gram audit.
def lsmall(x):
    t=(x-1)/(x+1);s=sum(2*t**(2*j+1)/(2*j+1) for j in range(24))
    return s,s+2*t**49/(49*(1-t*t))
L2=lsmall(F(2))
def ln(x):
    if x<1:
        a,b=ln(1/x);return -b,-a
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    a,b=lsmall(x/(2**k));return a+k*L2[0],b+k*L2[1]
U=F(74,1000);a=F(3,4);x0=F(16,9);degW=sum(F(w,288)*(len(p)-1) for p,w in zip(polys[1:],weights[1:]))
# Radius 1 through 4/3: 2G >= 2+(5/4)ln x.
assert F(1194,576)-2 < U
assert F(1360,576)-2-F(1,2)*ln(x0)[0]<U
# Radius 4/3 through 2: tangent to 2exp(t)-t/ln 2 at t0=ln x0.
for x,K in [(x0,1360),(F(4),1670)]:
    # Exact lower endpoint of tangent expressed without cancellation.
    tanlow=2*x0-ln(x0)[1]/L2[0]+(2*x0-1/L2[0])*ln(x/x0)[0]
    assert F(K,576)+a*ln(x)[1]-tanlow<U
# r>=2: upper bound derivative of log2(4+r)+degW*log2(1+r)-2r²
#                  +2log2 r+1.5ln r  is strictly negative.
assert 1/(6*L2[0])+degW/(3*L2[0])-8+(2/L2[0]+F(3,2))/2 < 0
assert ln(F(6))[1]/L2[0]+degW*ln(F(3))[1]/L2[0]-8+2+a*ln(F(4))[1]<U
assert U*28< 2*a*ln(F(4))[0]
print('global log bound < 74/1000; all retained p of degree <=28 pass')
