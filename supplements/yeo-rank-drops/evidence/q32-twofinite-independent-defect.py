"""Exact F6, q32, E95 a=5 exclusion; squared volumes per Q32-Fourth-Drop-Structural-Reduction."""
from fractions import Fraction as F
from math import isqrt
R=31
def cap(r):
 # choose a rational upper for sqrt(R/r)
 t=10**6; h=isqrt(R*t*t//r)+1
 assert h*h*r>R*t*t
 baseline=(4+F(h,t))**(2*r)*F(R,r)**r
 reduced=F(R,r)**r if r==1 or R>=16*r else 16*F(R-16,r-1)**(r-1)
 return reduced*baseline
vs=[cap(r) for r in range(1,155)]
assert all(t<2**120 for t in vs)  # stronger than 2^128
print("154 exact rational cases, max at r="+str(1+vs.index(max(vs)))+"; square <2^120")
