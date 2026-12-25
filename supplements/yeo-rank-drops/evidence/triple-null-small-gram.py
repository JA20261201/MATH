#!/usr/bin/env python3
"""Exact rational checks for the g=3, w=42 determinant gap, no transcendental calls."""
from fractions import Fraction as Q
from functools import cache

def unit_log_bounds(x):
    assert 1<=x<=2
    t=(x-1)/(x+1)
    bot=sum((2*t**(2*i+1)/(2*i+1) for i in range(20)),Q(0))
    return bot,bot+2*t**41/(41*(1-t*t))
@cache
def log_bounds(x):
    if x<1:
        lo,hi=log_bounds(1/x)
        return -hi,-lo
    shift=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**shift:shift-=1
    lo,hi=unit_log_bounds(x/2**shift); l2,h2=unit_log_bounds(Q(2))
    return lo+shift*l2,hi+shift*h2

W=tuple(Q(t,10000) for t in (4591,247,874,113,113))
def factors(x):return x,x-1,2*x-1,3*x-1,5*x*x-5*x+1
def deriv(x):return 1-sum(w*d/p for w,d,p in zip(W,(1,1,2,3,10*x-5),factors(x)))
def interval_lower(l,r):
    assert l>1 and r>=l
    return l-1-sum(w*log_bounds(v)[1] for w,v in zip(W,factors(r)))
def ceil6(q):return -((-q*10**6)//1)
def floor6(q):return (q*10**6)//1
a,b=Q(1069567,10**6),Q(1069568,10**6)
assert deriv(a)<0<deriv(b) and interval_lower(a,b)>Q(8,100)
assert interval_lower(Q(3,2),Q(3,2))>Q(23,100)
assert deriv(Q(16))>Q(9,10)
S=interval_lower(Q(16),Q(16))
budget=42-3*S-W[0]*log_bounds(Q(100))[0]
assert budget<Q(177,1000) and budget/Q(9,10)<Q(1,5)
print('F minimum x>1 lower (millionths)',floor6(interval_lower(a,b)),'F(1.5) lower',floor6(interval_lower(Q(3,2),Q(3,2))))
print('F prime at 16 lower (millionths)',floor6(deriv(Q(16))),'residual budget upper',ceil6(budget))
for k in range(3):
    bound=(15+Q(1,15))**3/Q(2**k)*((Q(16,5)+Q(k,2))/9)**9
    assert bound<1
    print('positive residual count',k,'unit-resultant upper (millionths)',ceil6(bound))
upper=(16+Q(1,15))**3*Q(5,8)**8
assert upper<97
print('Gram product upper (millionths)',ceil6(upper),'contradicts P>=100')
