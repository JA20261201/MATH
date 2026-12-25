"""Separate scalar audit of uniform volume estimate (use a square-root tangent and rational upper exp(-z) from alternating series)."""
from fractions import Fraction as Q
from math import factorial as fac
# Exact endpoint for large lower-rank bucket: (4+sqrt(y))^2<=16y for y>=2, then 16*2^3<16^2 and log derivative 3/2<ln16.
ln2=2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(7))
assert Q(3,2)<4*ln2
e=sum(Q(1,fac(i)) for i in range(9))
x=Q(48,31);B=16*(8*x/e+(x/e)**2)
assert B*B<2**13
for lo,hi,C,p in [(16,24,Q(3),Q(135,100)),(24,48,Q(3),Q(135,100)),(48,60,Q(3,2),Q(95,100)),(60,64,Q(15,11),Q(91,100))]:
 z=1+p/(2*(4+p));Qexp=sum((-z)**i/fac(i) for i in range(15)) # alternating remainder sign after second term
 G=2/ln2*(C/(2*p*(4+p))+(4+p)*Qexp)
 assert G>4
 for b in (lo,hi):
  D=8 if lo==16 else b-16
  assert Q(13,2)+G*D<4*b
 print(lo,hi,'endpoint margins (> thousandths of a bit)',[int((4*b-Q(13,2)-G*(8 if lo==16 else b-16))*1000) for b in (lo,hi)])
