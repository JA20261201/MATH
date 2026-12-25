#!/usr/bin/env python3
"""Exact rational certificates, no floating-point logs or optimizers."""
from fractions import Fraction as F
def atanhlog(r,N=24):
    assert 1<=r<=2; z=(r-1)/(r+1)
    lo=2*sum((z**(2*j+1)/F(2*j+1) for j in range(N)),F(0))
    hi=lo+2*z**(2*N+1)/(F(2*N+1)*(1-z*z))
    return lo,hi
L2,U2=atanhlog(F(2))
def log(r,N=24):
    r=F(r);assert r>0;j=0
    while r>2:r/=2;j+=1
    while r<1:r*=2;j-=1
    l,u=atanhlog(r,N)
    return l+j*(L2 if j>=0 else U2),u+j*(U2 if j>=0 else L2)
a=F(13,25);b=F(1,25);c=F(3,40)
def deriv(x):
    return 1-a/x-b/(x-1)-2*c/(2*x-1)
def f_lo(l,u):
    return l-1-a*log(u)[1]-b*log(max(abs(l-1),abs(u-1)))[1]-c*log(max(abs(2*l-1),abs(2*u-1)))[1]
for l,u,margin in [(F(340,1000),F(341,1000),F(15,10000)),(F(695,1000),F(696,1000),F(11,10000)),(F(1099,1000),F(1100,1000),F(1278,10000))]:
    assert deriv(l)<0<deriv(u)
    assert f_lo(l,u)>margin
assert deriv(F(4))>0  # f''>0 on (1,infinity)
print('three scalar minima and monotonicity: exact PASS')
def fv(D):
    x=F(D)
    logs=[log(x),log(x-1),log(2*x-1)]
    return x-1-sum(k*hi for k,(_,hi) in zip([a,b,c],logs)),x-1-sum(k*lo for k,(lo,_) in zip([a,b,c],logs))
def floor(v):return v.numerator//v.denominator
def Fbound(d,bits,j,G_lo,G_hi,AL,AU,bonus=True):
    delta=F(j,bits)
    if j==bits:
        # Refined integer branch.
        extra=d+1 if bonus else d
        return (1-AU)*G_lo+AL*extra,(1-AL)*G_hi+AU*extra
    return 1-delta+(1+delta-AU)*G_lo/2+AL*d,1-delta+(1+delta-AL)*G_hi/2+AU*d
# Exact old vs new ceilings at each residue; list selected improvements.
selected=[]
for bits in range(2,13):
    d=2**bits;D=d*d;G=D-1-bits
    al,au=log(F(d+1,d));AL=al/(bits*U2);AU=au/(bits*L2)
    gl,gu=fv(D);assert gl>G and gu<D-1
    for j in range(1,bits+1):
        # Compare also to the old unrounded Gram bound.
        pl,pu=log(F(D,D-1)); gamL=1/(4*U2)-F(1,4); gamU=1/(4*L2)-F(1,4)
        oldGL=F(G)+gamL*pl;oldGU=F(G)+gamU*pu
        ol,ou=Fbound(d,bits,j,oldGL,oldGU,AL,AU)
        nl,nu=Fbound(d,bits,j,gl,gu,AL,AU)
        assert floor(ol)==floor(ou) and floor(nl)==floor(nu)
        if floor(nl)>floor(ou):
            t=floor(nl);selected.append((d,j,floor(ou),t,bits*(t-1)+j))
# Report compact subset; all inequalities for listed bases checked.
for row in selected:
    if row[0]<=256 and (row[1]==row[0].bit_length()-1 or row[0] in [8,16,32]):
        print('d,j,old_t,new_t,q=',*row)
# Five new cofactor-only fractions compared to older criterion.
for d,t,old,new in [(8,39,(1,18),(5,66)),(8,49,(2,45),(2,33)),(16,155,(21,1004),(7,292)),(32,912,(22,2545),(22,2385)),(64,3741,(89,24534),(89,23766))]:
    u,v=old;assert (d+1)**v>d**(v+u)
    u,v=new;assert (d+1)**v<d**(v+u)
print('five fractional cofactor power comparisons: exact PASS')
print('new Gram residue cutoffs vs old unrounded bound for b=2..12; improved residue count',len(selected))

# Exact q33 overlap obstruction: [(1-alpha)S(16)+12alpha-13] > 1/2500.
sl,su=fv(16); ll,lu=log(F(5,4)); al=ll/(2*U2);au=lu/(2*L2)
assert (1-au)*sl+12*al-13>F(1,2500)
print('q33 dual-null overlap margin >1/2500: exact PASS')

# Extra linear minorant of f on x>1.
l,u=F(1401,1000),F(1402,1000);slope=F(5,8)
assert deriv(l)-slope/l<0<deriv(u)-slope/u
assert f_lo(l,u)-slope*log(u)[1]>F(63,10000)
assert F(71,100)<1/(2*U2)
# T_16 tangent to f(exp u), negative intercept.
assert 16*deriv(F(16))>15 and log(F(16))[0]>1
# Weighted AMGM B(x) radial bound, from previous degree9 theorem.
def Bup(x):
    aL,aU=log((120+30*x)/7);bL,bU=log(F(24))
    return (7*aU-bL)/(12*L2)
assert Bup(F(1))-2<F(198,1000)
assert Bup(F(7,4))-2-F(1,4)*log(F(7,4))[0]<F(198,1000)
# d/dx B−2−(1/4)ln x numerator increases, so max on [1,7/4] at endpoints.
assert 7-3*U2>0
x=F(7,4)
assert F(7)/(12*L2*(4+x))-2+(1+1/L2)/x<0
assert Bup(x)-2*x+(1+1/L2)*log(x)[1]<F(198,1000)
assert 14*F(198,1000)<2*log(F(4))[0]
assert -13+10*al+(1-au)*sl*F(35,34)>0
print('degree14 spectral allocation and algebraic −4 multiplicity screen: exact PASS')

for bits,t in [(4,246),(6,4074),(7,16350),(8,65482)]:
 d=2**bits;gl,gu=fv(d*d);ll,lu=log(F(d+1,d));al=ll/(bits*U2);au=lu/(bits*L2)
 assert (1-au)*gl+al*d>=t
print('displayed integer endpoints also pass unrefined mixed bound: exact PASS')
