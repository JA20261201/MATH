#!/usr/bin/env python3
"""Rational checks of the five-factor Gram function and rank-free support comparison."""
from fractions import Fraction as F
from math import isqrt
def log_unit(r,N=24):
    assert 1<=r<=2
    z=(r-1)/(r+1)
    l=2*sum((z**(2*i+1)/F(2*i+1) for i in range(N)),F(0))
    return l,l+2*z**(2*N+1)/(F(2*N+1)*(1-z*z))
L2,U2=log_unit(F(2))
def log(r):
    r=F(r); assert r>0; j=0
    while r>2:r/=2;j+=1
    while r<1:r*=2;j-=1
    l,u=log_unit(r)
    return l+j*(L2 if j>=0 else U2),u+j*(U2 if j>=0 else L2)
w=[F(k,10000) for k in (4591,247,874,113,113)]
def Q(x):return 5*x*x-5*x+1
def pol(x):return [x,x-1,2*x-1,3*x-1,Q(x)]
def der(x):
    return 1-sum(k*a/b for k,a,b in zip(w,[1,1,2,3,10*x-5],pol(x)))
def flo(l,u):
    vals=[max(abs(a),abs(b)) for a,b in zip(pol(l),pol(u))]
    if l<=F(1,2)<=u: vals[-1]=max(vals[-1],abs(Q(F(1,2))))
    return l-1-sum(k*log(v)[1] for k,v in zip(w,vals))
def fval(x):
    x=F(x); logs=[log(abs(v)) for v in pol(x)]
    return x-1-sum(k*u for k,(l,u) in zip(w,logs)),x-1-sum(k*l for k,(l,u) in zip(w,logs))
def f_old(x):
    x=F(x); logs=[log(x),log(x-1),log(2*x-1)]
    ww=[F(13,25),F(1,25),F(3,40)]
    return x-1-sum(k*u for k,(l,u) in zip(ww,logs)),x-1-sum(k*l for k,(l,u) in zip(ww,logs))
for i,a in enumerate([244400,304735,366176,667081,786472,1069567]):
    l,u=F(a,10**6),F(a+1,10**6)
    assert der(l)<0<der(u)
    assert flo(l,u)>F(7,10000)  # all six minima strictly positive
    # root intervals: each bracket lies in unique interval, verify by signs/order
    assert Q(l)*Q(u)>0
assert Q(F(244401,10**6))>0 and Q(F(304735,10**6))<0
assert Q(F(667082,10**6))<0 and Q(F(786472,10**6))>0
assert F(304736,10**6)<F(1,3)<F(366176,10**6)<F(366177,10**6)<F(1,2)<F(667081,10**6)
assert F(786473,10**6)<1<F(1069567,10**6)
assert der(F(4))>0
sl,su=fval(16)
assert F(1323645,100000)<sl<su<F(1323646,100000)
assert sl>f_old(16)[1]
assert fval(4)[0]>f_old(4)[1]
# for D>=16 difference >= .0299 ln D - .0124 ln2 - .0113 ln15 + .0153 ln(1-1/D)
assert F(299,10000)*log(16)[0]-F(124,10000)*U2-F(113,10000)*log(15)[1]+F(153,10000)*log(F(15,16))[0]>0
print("five-factor scalar minima, monotonicity, and uniform improvement over old Gram for D>=16 and D=4: PASS")
def alpha(d):
    bits=d.bit_length()-1;al,au=log(F(d+1,d))
    return al/(bits*U2),au/(bits*L2)
al,au=alpha(4)
# Full square coefficient p>=1+8g. With lambda=.5, beta=12.5+4alpha-S/2.
bl=F(25,2)+4*al-su/2
bu=F(25,2)+4*au-sl/2
assert F(6525,1000)<bl<bu<F(6526,1000)
rate=F(653,100) # 6.53
assert bu+au/38<rate
def ceil(x):return -((-x.numerator)//x.denominator)
def floor(x):return x.numerator//x.denominator
for g in range(1,38):
    W=ceil(sl*g); P=1+8*g
    # e >= 17h - (17g - expression). alpha coefficient may have either sign; use lower expression.
    # expression=.5 W + .5 P + .5(g-1) + alpha(4g-P)
    k=4*g-P
    gain=F(W+P+g-1,2)+k*(al if k>=0 else au)
    debt=floor(17*g-gain)
    assert debt<rate*g,(g,debt,rate*g)
print("q33 all g: e > 17h - 6.53g per mixed component; exact 37 small-g integer checks and analytic tail")
slold,suold=f_old(16)
assert F(25,2)+5*au-slold/2<7
print("q33 /7 even previous Gram: exact PASS")
for g,K,expected in [(1,7,5),(2,12,12),(3,16,18)]:
    W=ceil(sl*g);P=1+8*g;k=K-P
    gain=F(W+P+g-1,2)+k*(al if k>=0 else au)
    assert floor(17*g-gain)<=expected
print("normalized small-nullity intercepts 5,12,18: exact PASS")

# Fractional endpoints from rank-free support p and new Gram.
# Compare against previous release 68 unrounded refined method.
def cutoff(d,j,old=False):
    b=d.bit_length()-1;D=d*d;al,au=alpha(d);s0,s1=(f_old(D) if old else fval(D))
    delta=F(j,b)
    if j==b:
        # prior integer branch plus alpha extra, current same refined formula
        return (1-au)*s0+al*(d+1),(1-al)*s1+au*(d+1)
    assert delta<1-au
    if old:
        return 1-delta+(1+delta-au)*s0/2+al*d,1-delta+(1+delta-al)*s1/2+au*d
    return 1-delta+delta*s0+(1-delta-au)*F(D,2)+al*d,1-delta+delta*s1+(1-delta-al)*F(D,2)+au*d
selected=[]
for b in range(2,13):
    d=2**b
    for j in range(1,b+1):
        l,u=cutoff(d,j,False);a,z=cutoff(d,j,True)
        assert floor(l)==floor(u) and floor(a)==floor(z)
        if floor(l)>floor(a):
            t=floor(l);assert t<=d*d;selected.append((d,j,floor(a),t,b*(t-1)+j))
for d,j,t0,t,q in selected:
    if d<=256:print("d,residue,old_t,new_t,q",d,j,t0,t,q)
print("strictly improved residues for b=2..12",len(selected))
