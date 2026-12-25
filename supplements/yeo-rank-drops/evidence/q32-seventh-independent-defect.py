from fractions import Fraction as F
from math import isqrt
for R in [46,47]:
 vs=[]
 for r in range(1,R-7+1): # E=64+R; rank X<=E−(13*5+2)−4=R−7
  t=10**7; b=isqrt(R*t*t//r)+1
  assert b*b*r>R*t*t
  bas=(4+F(b,t))**(2*r)*F(R,r)**r
  red=F(R,r)**r if R>=16*r else 16*F(R-16,r-1)**(r-1)
  vs.append(bas*red)
 k=max(vs)
 print(R,len(vs),1+vs.index(k),(k.numerator//k.denominator).bit_length())
 assert k < 2**192
