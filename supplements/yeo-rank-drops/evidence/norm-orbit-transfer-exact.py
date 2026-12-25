#!/usr/bin/env python3
"""Exact elementary comparisons for norm-transfer and five-factor Gram angular minorants."""
from fractions import Fraction as F
from functools import lru_cache
def lsmall(x):
    t=(x-1)/(x+1);assert 0<=t<=F(1,3)
    a=sum(2*t**(2*j+1)/(2*j+1) for j in range(28))
    return a,a+2*t**57/(57*(1-t*t))
L2=lsmall(F(2))
@lru_cache(None)
def ln(x):
    x=F(x)
    if x<1:
        a,b=ln(1/x);return -b,-a
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    a,b=lsmall(x/(2**k));return a+k*L2[0],b+k*L2[1]
L=lambda x:ln(F(x))[0]
U=lambda x:ln(F(x))[1]
A,C,K,V,W=[F(v,10000) for v in (4591,247,874,113,113)]
ell=F(54,100);cap=F(76,100)
def pol(x):return 5*x*x-5*x+1
def der(x):return 1-(A+ell)/x-C/(x-1)-2*K/(2*x-1)-3*V/(3*x-1)-W*(10*x-5)/pol(x)
left,right=F(1001,1000),F(3)
assert der(left)<0<der(right)
for _ in range(26):
    m=(left+right)/2
    if der(m)<0:left=m
    else:right=m
bound=left-1-(A+ell)*U(right)-C*U(right-1)-K*U(2*right-1)-V*U(3*right-1)-W*U(pol(right))
assert bound>F(1,1000)
assert (ell+cap)*L(F(3,2))>F(1,2)
assert A+C+2*K+F(7,2)*V+5*W<cap
assert (3*F(3,2)-1)**2<F(3,2)**7
D=F(16)
S=D-1-A*U(D)-C*U(D-1)-K*U(2*D-1)-V*U(3*D-1)-W*U(pol(D))
assert S>F(1323645,100000)
# The tangent T_D to F(exp u) has positive slope and T_D(0)<0 for every D>=16:
# each root r lies in [0,1], so D/(D-r)<=16/15; F(D)<=D-1.
assert (A+C+K+V+2*W)*F(16,15)<1
assert L(16)>1
# Same cycle-69 three-circle proof using new minorants and a smaller log correction.
q0=F(74,1000);eta=F(58,100);x0=F(16,9)
assert F(1194,576)-2<q0
assert F(1360,576)-2+(eta-2*ell)*L(x0)<q0
for x,KK in [(x0,1360),(F(4),1670)]:
    tangentlow=2*x0-2*cap*U(x0)+(2*x0-2*cap)*L(x/x0)
    assert F(KK,576)+eta*U(x)-tangentlow<q0
deg=F(48+48+18+32,288)
# M(r)<=log2(4+r)+deg log2(1+r) for r>=2; derivative of M-2r²+
# (4cap+2eta)ln r is then negative. At r=2 use direct scalar majorant.
assert 1/(6*L2[0])+deg/(3*L2[0])-8+(4*cap+2*eta)/2<0
assert U(6)/L2[0]+deg*U(3)/L2[0]-8+(4*cap+2*eta)*U(2)<q0
theta_lo=2*eta*L2[0]
assert 4*theta_lo>=43*q0
assert F(45271,10000)>1+2*(15-S)
# General d>=8, b>=3: S_d=-ln(1-d^-2)<=1/(d²-1), chi=2b ell ln2 -1.
# alpha=chi/2 gives defect S_d/(chi ln2) and norm charge alpha.
chi=6*ell*L2[0]-1
assert chi>0 and 3*chi**2*L2[0]*F(63,64)>3
print('five-factor positive slope .54; minimum residual > .001 at',float(left),float(right))
print('S_new(16) > 13.23645; angular gap < .074 with weight .58; 2<=q<=43 pays')
print('q33 h>=4.5271a suffices; b>=3, q<=1.5*b*d² is in the general transfer window')

for bb,th in [(3,F(882,100)),(4,F(14785,1000))]:
    dd=F(4**bb)
    loss=A*U(dd)+C*U(dd-1)+K*U(2*dd-1)+V*U(3*dd-1)+W*U(pol(dd))
    assert 1+bb*loss<th
print('first excess precision: d8 at h>=8.82a and d16 at h>=14.785a')
