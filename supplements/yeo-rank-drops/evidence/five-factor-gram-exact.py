#!/usr/bin/env python3
"""Exact rational certificate for the quadratic Gram resultant, using no transcendental library."""
from fractions import Fraction as F

def two_log_bounds(x):
    # pre: 1 <= x <= 2; log x = 2 atanh t
    t=(x-1)/(x+1)
    s=sum(2*t**(2*j+1)/(2*j+1) for j in range(24))
    return s,s+2*t**49/(49*(1-t*t))
ln2=two_log_bounds(F(2))
def logs(x):
    if x<1:
        a,b=logs(1/x);return -b,-a
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    a,b=two_log_bounds(x/(2**k))
    return a+k*ln2[0],b+k*ln2[1]
W=[F(w,10000) for w in [4591,247,874,113,113]]
def q(x):return [x,x-1,2*x-1,3*x-1,5*x*x-5*x+1]
def fp(x):
    return 1-sum(w*d/v for w,d,v in zip(W,[1,1,2,3,10*x-5],q(x)))
def fraclower(x,k=10**9):return F((x.numerator*k)//x.denominator,k)
for n in [244400,304735,366176,667081,786472,1069567]:
    l,r=F(n,10**6),F(n+1,10**6)
    assert fp(l)<0<fp(r) and not (l<=F(1,2)<=r)
    lb=l-1-sum(w*logs(max(abs(u),abs(v)))[1] for w,u,v in zip(W,q(l),q(r)))
    assert lb>F(7,10000)
    print('stationary bracket numerator',n,'lower bound',fraclower(lb))
S=F(15)-sum(w*logs(v)[1] for w,v in zip(W,q(F(16))))
assert S>F(1323645,100000)
al=logs(F(5,4))[0]/logs(F(4))[1]; ah=logs(F(5,4))[1]/logs(F(4))[0]
assert F(16096,100000)<al<=ah<F(16097,100000)
beta=F(33,2)-4*al-(F(3,4)-ah/2)*S
assert beta<F(699411,100000)
print('S lower bound',fraclower(S),'beta upper',-fraclower(-beta))
assert fp(F(16))>0

# S_new - S_old >= .0299 log D + .0153 log(15/16) - .0124 log 2 - .0113 log 3 - .0113 log 5, D>=16.
diff_lower=F(299,10000)*logs(F(16))[0]+F(153,10000)*logs(F(15,16))[0]-F(124,10000)*logs(F(2))[1]-F(113,10000)*(logs(F(3))[1]+logs(F(5))[1])
assert diff_lower>F(41,1000)
assert fp(F(4))>0
def floor(x):return x.numerator//x.denominator
def interval_S(d,qs,ws):
    D=F(d*d)
    lo=D-1-sum(w*logs(abs(z))[1] for w,z in zip(ws,qs))
    hi=D-1-sum(w*logs(abs(z))[0] for w,z in zip(ws,qs))
    return lo,hi
for b in [10,11,13,16,20,32,40,50,64]:
    d=2**b;D=F(d*d)
    new=interval_S(d,q(D),W)
    old=interval_S(d,[D,D-1,2*D-1],[F(52,100),F(4,100),F(75,1000)])
    l,u=logs(F(d+1,d));al=l/logs(F(d))[1];ah=u/logs(F(d))[0]
    # Compare new unrefined and old refined cutoffs for integral q/b.
    N=(1-ah)*new[0]+al*d; old_upper=(1-al)*old[1]+ah*(d+1)
    new_upper=(1-al)*new[1]+ah*d; old_lower=(1-ah)*old[0]+al*(d+1)
    assert floor(N)==floor(new_upper) and floor(old_upper)==floor(old_lower)
    assert floor(N)>floor(old_upper)
    print('path b, L, q, integer cutoff gain',b,floor(N),b*floor(N),floor(N)-floor(old_upper))
