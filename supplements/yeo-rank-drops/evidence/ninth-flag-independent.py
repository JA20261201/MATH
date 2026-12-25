"""Independent certificate: exact comparison in Q(sqrt(R*(r-1))), no logarithms or numerical roots."""
from fractions import Fraction as F
from math import isqrt

def power(a,b,k,n):
    u,v=1,0
    while n:
        if n%2:
            u,v=u*a+v*b*k,u*b+v*a
        a,b=a*a+b*b*k,2*a*b
        n//=2
    return u,v

def cap(R,r,sharper):
    D=R-16
    if r==1: return F(R*R*D),0,0
    h=r-1
    k=R*h
    aa,bb=power(16*h+R,8,k,h)
    # (4*sqrt(D/h)+sqrt(R*D)/h)^(2h)
    pref=R*D*F(D,h*h)**h
    if R>=16*r: pref*=F(R,r)**r
    else: pref*=16*F(D,h)**h*(F(h**h,r**r) if sharper else F(1,r))
    return aa*pref,bb*pref,k

def smaller(x,y):
    u,v,k=x
    d=y-u
    return d>0 and (d*d)>v*v*k

seen=[]
for s in range(4,7):
    H=9-s
    for R in range(15*H+1,144-16*s):
        peak=[]
        for sharper in (False,True):
            bits=[]
            for r in range(1,R+2*s-13):
                x=cap(R,r,sharper)
                n=next(b for b in range(64*H+1) if smaller(x,2**b))
                bits.append(n)
            peak.append(max(bits))
        print(s,H,R,'coarse/true-flag exponent',*peak,'target',64*H)
        seen.append(tuple(peak))
expected=[305,310,314,319,236,241,246,165,170]
assert [x for x,y in seen]==expected and all(y<=x for x,y in seen)
