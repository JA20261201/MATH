"""Exact one-dimensional outward interval certificate, independent envelope for C_j.
Use Bernoulli's exponential bound instead of optimizing the two exact power products.
"""
from math import isqrt
from fractions import Fraction as Q
def rootup(n,d):
    m=isqrt((n<<96)//d)+1
    return Q(m,2**48)
def vol(R,r):
    D=R-16
    if r==1:return Q(R*R*D)
    t=r-1
    a=4*rootup(D,t)+rootup(R*D,t*t)
    if 16*r<=R:return R*D*Q(R,r)**r*a**(2*t)
    # t>=D/16, v/D distributed between the X- and T-flags.
    # y(1-y)^(2t)≤1/(2*t*e), y²(1-y)^(2t)≤1/(t²*e²).
    c=Q(27,10)
    return 16*D*(Q(8,t)/c+Q(D,t*t)/c**2)*Q(D,t)**t*a**(2*t)
def bit(x):
    if x<1:return 0
    i=max(0,x.numerator.bit_length()-x.denominator.bit_length())
    while 2**i<=x:i+=1
    return i
for s in range(4,8):
 H=10-s
 E=[max(bit(vol(R,r)) for r in range(1,(R-45 if s==4 else R+2*s-14)+1)) for R in range(15*H+1,16*H)]
 print("s",s,"upper exponents",E,"threshold",64*H);assert all(i<=64*H for i in E)
