#!/usr/bin/env python3
"""Exact rational scalar certificates; no floating point or matrix enumeration."""
from fractions import Fraction as F

def log_unit(r, N=32):
    z=(r-1)/(r+1)
    l=2*sum((z**(2*i+1)/F(2*i+1) for i in range(N)), F(0))
    return l,l+2*z**(2*N+1)/(F(2*N+1)*(1-z*z))
L2,U2=log_unit(F(2))
def log(r):
    r=F(r)
    assert r>0
    j=0
    while r>2:r/=2;j+=1
    while r<1:r*=2;j-=1
    l,u=log_unit(r)
    return l+j*(L2 if j>=0 else U2),u+j*(U2 if j>=0 else L2)
def alpha(d):
    lo,hi=log(F(d+1,d))
    l,u=log(d)
    return lo/u,hi/l

c=F(339,1000)
a,b,z=map(lambda k:F(k,100000),(45253,648,2495))
def poly(x):return [x,2*x-1,3*x-1]
def der(x):return 1+c-sum(w*k/p for w,k,p in zip((a,b,z),(1,2,3),poly(x)))
def kap(D):
    logs=[log(abs(x)) for x in poly(F(D))]
    return D-1-sum(w*u for w,(l,u) in zip((a,b,z),logs)),D-1-sum(w*l for w,(l,u) in zip((a,b,z),logs))
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)
def lower_string(x,scale=10**9):return str(floor(x*scale))+'/'+str(scale)
brackets=[262962,412385,519418]
for n in brackets:
    l,u=F(n,10**6),F(n+1,10**6)
    assert der(l)<0<der(u)
    lb=(1+c)*l-1-sum(w*log(max(abs(x),abs(y)))[1] for w,x,y in zip((a,b,z),poly(l),poly(u)))
    assert lb>F(1,5000)
    print('stationary bracket',n,'lower bound',lower_string(lb))
assert F(brackets[0]+1,10**6)<F(1,3)<F(brackets[1],10**6)<F(brackets[1]+1,10**6)<F(1,2)<F(brackets[2],10**6)
assert der(F(16))>0
al,au=alpha(4);theta_lo=F(1,2)-au
assert c<theta_lo
# For M>=5, extra a*ln(M)-theta >2alpha, for any d>=4.
assert a*log(5)[0]>F(1,2)+au
# For M<=4 use support v<=2r+3 and w>= (D-1-lnD)s.
# A lower bound on margin after subtraction of kappa*s:
# theta*(D-5-2lnD)-(1-a-b-z)*lnD at s>=1, D>=16.
# It increases in D (derivative lower bound at 16), and theta>=theta_lo.
Lu=log(16)[1]
assert theta_lo*(11-2*Lu)-(1-a-b-z)*Lu>2*au
assert theta_lo*(1-F(2,16))-(1-a-b-z)/16>0
kl,ku=kap(16)
assert F(1362700,100000)<kl<ku<F(1362701,100000)
beta=F(25,2)+4*au-kl/2
assert beta<F(6331,1000)
print('kappa(16)>',lower_string(kl),'beta<',str(ceil(beta*10**9))+'/1000000000')
print('uniform q33 E>16h for h>=6.331g and h>0, no finite g exceptions')

# Sharp square alignment arithmetic used by strict support packing.
D=16; cs=F(1,2*D+3)
mu=(1+F(1,D-1))**2/4
th=(1+mu)*F(D+2,2*D)
assert th==F(2601,3600)
assert 4*(1-th)>1+cs
# Stronger p gives delta=0 weak block estimate with all-g coefficient 3*6.089.
rate=F(6089,1000)
# Floor of twice the debt, before rounding 2e.
for g in range(1,201):
    debt=(17+8*au)*g+2*au-2*(1-au)*ceil(F(g,70))
    assert floor(debt)<3*rate*g,(g,floor(debt),3*rate*g)
assert (17+8*au-2*(1-au)/70)+2*au/201<3*rate
print('combined strict square support: 6.089 all-g mixed weak block comparison')

# Compare cycle69 unrounded criterion with improved joint criterion for delta<=1/2.
W=[F(k,10000) for k in (4591,247,874,113,113)]
def old_gram(D):
    p=[D,D-1,2*D-1,3*D-1,5*D*D-5*D+1]
    ls=[log(x) for x in p]
    return D-1-sum(w*u for w,(l,u) in zip(W,ls)),D-1-sum(w*l for w,(l,u) in zip(W,ls))
adv=[]
for bits in range(2,17):
    d=2**bits;D=d*d;al,au=alpha(d)
    kl,ku=kap(D);sl,su=old_gram(D)
    assert kl>su
    for j in range(1,bits//2+1):
        de=F(j,bits);coef=1-de
        # t cutoff: use joint inequality; compare directly to immediately previous support/Gram inequality.
        lo0=coef+de*sl+(coef-au)*F(D,2)+al*d
        hi0=coef+de*su+(coef-al)*F(D,2)+au*d
        lo1=coef+de*kl+(coef-au)*F(D,2)+al*d
        hi1=coef+de*ku+(coef-al)*F(D,2)+au*d
        assert floor(lo0)==floor(hi0) and floor(lo1)==floor(hi1)
        t0,t1=floor(lo0),floor(lo1)
        assert t1>=t0 and t1<=D
        if t1>t0:
            adv.append((d,j,t0,t1,bits*(t1-1)+j))
for v in adv:print('d,j,prior_t,new_t,q',*v)
print('improved fractional residue cutoffs b=2..16:',len(adv))
# Asymptotic uniform gain over five-factor Gram: logs leading coefficients difference .6051 vs .50891? exact:
gain=sum(w*(2 if i==4 else 1) for i,w in enumerate(W))-(a+b+z)
assert gain>F(1,10)
print('log(D) coefficient in kappa-S:',gain)
