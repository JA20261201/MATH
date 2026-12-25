"""Base four, s=4..7, ninth-to-tenth obstruction; outward rational square roots.
Independent of the quadratic-ring certificate and its exponent search."""
from math import isqrt
from fractions import Fraction as F
S=10**7
def upper_sqrt(x):
 n=isqrt(x.numerator*S*S//x.denominator)
 return F(n+1,S)
def upper(R,r):
 D=R-16
 if r==1:return R*R*D
 t=r-1
 a=4*upper_sqrt(F(D,t))+upper_sqrt(F(R*D,t*t))
 if R>=16*r:return R*D*a**(2*t)*F(R,r)**r
 n=2*t
 P1=F(n**n,(n+1)**(n+1))
 P2=F(4*n**n,(n+2)**(n+2))
 return a**(2*t)*16*F(D,t)**t*D*(16*P1+D*P2)
for s in range(4,8):
 H=10-s
 for R in range(15*H+1,16*H):
  rr=R-45 if s==4 else R+2*s-14
  assert all(upper(R,r)<2**(64*H) for r in range(1,rr+1))
 print('s,H,number of closed R:',s,H,H-1)
