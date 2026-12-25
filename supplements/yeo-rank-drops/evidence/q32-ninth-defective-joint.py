"""Joint first-transfer/Hadamard codimension-one flag, d=4 at q=32."""
from fractions import Fraction as Q
from math import isqrt
def sqrt_up(x):
    x=Q(x); D=10**9; u=isqrt(x.numerator*D*D//x.denominator)+1
    assert u*u*x.denominator>x.numerator*D*D
    return Q(u,D)
def cap(R,r):
    D=R-16
    assert D>0 and r>0
    if r==1:return R*R*D # Max original, conservative; r=1 only.
    a=4*sqrt_up(Q(D,r-1))+sqrt_up(R*D)/(r-1)
    if R>=16*r: X=Q(R,r)**r; joint=1
    else:
        X=16*Q(D,r-1)**(r-1)
        # max_{0<=x<=1} x(1-x)^(r-1)<=1/r.
        joint=Q(1,r)
    return R*D*a**(2*(r-1))*X*joint
expected=[]
for s in (4,5,6):
    H=9-s
    for R in range(15*H+1,144-16*s):
        stop=R+2*s-14
        vals=[cap(R,r) for r in range(1,stop+1)]
        value=max(vals);rstar=vals.index(value)+1
        bits=0
        while 2**bits<=value:bits+=1
        assert 2**(bits-1)<=value<2**bits and bits<=64*H
        expected.append((s,H,R,stop,rstar,bits))
        print('s,H,R,rmax,argmax,strict exponent,target:',s,H,R,stop,rstar,bits,64*H)
assert len(expected)==9
