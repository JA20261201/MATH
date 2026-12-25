#!/usr/bin/env python3
"""Exact rational constants for the combined affine bound, and path cutoffs."""
from fractions import Fraction as F

def unit(r,N=32):
    z=(r-1)/(r+1)
    l=2*sum((z**(2*i+1)/F(2*i+1) for i in range(N)),F(0))
    return l,l+2*z**(2*N+1)/(F(2*N+1)*(1-z*z))
L2,U2=unit(F(2))
def log(r):
    r=F(r); j=0
    while r>2:r/=2;j+=1
    while r<1:r*=2;j-=1
    l,u=unit(r)
    return l+j*(L2 if j>=0 else U2),u+j*(U2 if j>=0 else L2)
def alpha(d):
    l,u=log(F(d+1,d));ll,uu=log(d)
    return l/uu,u/ll
def floor(x):return x.numerator//x.denominator
def ceil(x):return -floor(-x)

al,au=alpha(4);L=F(1987,200);B=F(45271,20000);weight=B/(B+L);debt=F(33,2)-5*al
ratio=2*B*debt/(L+2*B)
assert ratio<F(4914,1000)
assert 1+(debt-L-1)/L<F(148,100)
assert debt-L>1 and L<16
print('combined weight',weight,'ratio upper',F(ceil(ratio*10**9),10**9))
print('strict unconditional d4 q33 h>=4.914g,h>0; algebraic/geometric obstruction ratio <1.48')

# For all d>=4 the normalized K >= (d+1)g+gamma-1, gamma>=2.
# Quarter support: p-1>=(D/2+1/8)g.
# Sharp quarter tilt: w+(p-1)/2>=5(D-1)g/4.
W=[F(k,10000) for k in (4591,247,874,113,113)]
def S(D):
    ls=[log(x) for x in [D,D-1,2*D-1,3*D-1,5*D*D-5*D+1]]
    return D-1-sum(w*u for w,(l,u) in zip(W,ls)),D-1-sum(w*l for w,(l,u) in zip(W,ls))

assert 4*2*log(64)[1]/63+3*alpha(8)[1]<F(7,10)
adv=[]
for b in range(2,17):
    d=2**b;D=d*d;al,au=alpha(d);sl,su=S(D)
    # Stronger square support, quarter theorem for all d>=4.
    support=F(d,12) if d>=16 else F(1,4)
    if d==4: thlo=thhi=F(1,4)
    else:
        lg,ug=log(D); thlo,thhi=2*lg/(D-1),2*ug/(D-1)
        assert ug/(D-1)<F(1,6) and 4*(b-1)*ug/(D-1)+b*au<1
    for j in range(1,b+1):
        de=F(j,b)
        if j==b:
            oldlo,oldhi=(1-au)*sl+al*(d+1),(1-al)*su+au*(d+1)
            # alpha coefficient d+2-S can be negative; separate interval arithmetic
            lo,hi=(1-au)*sl+al*(d+2),(1-al)*su+au*(d+2)
            lo,hi=max(lo,1+sl),max(hi,1+su) # unrestricted norm transfer at integer precision
        else:
            assert de<1-au
            k=1-de
            oldlo,oldhi=k+(k-au)*F(D,2)+de*sl+al*d,k+(k-al)*F(D,2)+de*su+au*d
            lo,hi=k+(k-au)*F(D+support,2)+de*sl+al*(d+1),k+(k-al)*F(D+support,2)+de*su+au*(d+1)
            assert k-au>=2*de*thhi
            # Combined tilt, excess support only applied to leftover coefficient.
            l=k+(k-au)*F(D,2)+de*(D-1-thhi)+al*(d+1)+(k-au-2*de*thhi)*support/2
            u=k+(k-al)*F(D,2)+de*(D-1-thlo)+au*(d+1)+(k-al-2*de*thlo)*support/2
            lo,hi=max(lo,l),max(hi,u)
            # Norm-aware interpolation, allowing all q>=b in the path window.
            A0lo=(1-au)*F(D+support,2)+al*(d+1)
            A0hi=(1-al)*F(D+support,2)+au*(d+1)
            assert A0hi<1+sl
            nlo=k+k*A0lo+de*(1+sl)
            nhi=k+k*A0hi+de*(1+su)
            lo,hi=max(lo,nlo),max(hi,nhi)
        assert floor(oldlo)==floor(oldhi) and floor(lo)==floor(hi)
        t0,t1=min(D,floor(oldlo)),min(D,floor(lo))
        assert t1>=t0
        if t1>t0:adv.append((d,j,t0,t1,b*(t1-1)+j))
for x in adv:
    if x[0]<=256 or x[1]>=(x[0].bit_length()-1)-1: print('d,j,previous_t,new_t,q',*x)
print('strict gains vs cycle69 sufficient criterion b=2..16',len(adv))
