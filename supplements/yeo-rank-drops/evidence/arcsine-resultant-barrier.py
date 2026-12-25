#!/usr/bin/env python3
"""Exact dual obstruction at x=16 for integer resultants of degree at most two."""
from fractions import Fraction as F
from math import isqrt
from collections import Counter
m=F(99,200)
s=F(69,200) # half-width; interval [3/20,21/25]
u=s/2
def sqrt_lo(x):
    N=10**6
    return F(isqrt((x.numerator*N*N)//x.denominator),N)
def linearmean(D):
    return u if D<=s else (D+sqrt_lo(D*D-s*s))/2
def works(v,L):return v**50 * L**161>=1
# L(P) denotes exp integral log |P|. Handle P(16)=0 via linear factor.
lin=Counter()
for a in range(1,6):
    for b in range(-3,9):
        if abs(m*a-b)>=2:continue
        assert works(abs(16*a-b),a*linearmean(abs(m-F(b,a))))
        lin['tested']+=1
print('linear exceptional comparisons',lin)
def quad(a,b,c):
    v=abs(256*a+16*b+c)
    assert v>0
    # J>=u and J>=|r-m|/2 for every root r.
    L=max(a*u*u,abs(b+2*m*a)*u/4,abs(c+m*b+a*m*m)/4)
    if works(v,L):return 'coefficient'
    dd=b*b-4*a*c
    if dd<0:
        L=max(L,F(-dd,4*a))
    else:
        lo=sqrt_lo(F(dd));hi=lo+F(1,10**6)
        low=F(1)
        for sign in [-1,1]:
            ends=[F(-b,2*a)+sign*t/(2*a)-m for t in (lo,hi)]
            d=F(0) if min(ends)<=0<=max(ends) else min(abs(z) for z in ends)
            low*=linearmean(d)
        L=max(L,a*low)
    assert works(v,L),(a,b,c,dd,L)
    return 'root'
ct=Counter()
for a in range(1,34): # 1/u^2<34
    for b in range(-60,26): # |2ma+b|<4/u<24
        if abs(b+2*m*a)*u>=4:continue
        for c in range(-28,35): # |c+mb+am^2|<4
            if abs(c+m*b+a*m*m)>=4:continue
            dd=b*b-4*a*c
            if dd>=0 and isqrt(dd)**2==dd:continue # reducible, handled multiplicatively
            ct[quad(a,b,c)]+=1
print('quadratic exceptional comparisons',ct)
print('upper bound',15-F(161,50)*(1-m))
