"""Necessary local scalar cells, not realizability. Uses global conservative r,c,p degree/v ranges."""
from functools import cache
from fractions import Fraction as Q
from collections import Counter
from pathlib import Path
import json
U=10**6
h=693147
@cache
def ln(n):
 k=n.bit_length()-1; u=Q(n-2**k,n+2**k); return k*h+(2*U*(u+u**3/3+u**5/5)).__floor__()
facets=[(680000,12952150,655000,115000),(579930,13144298,604000,64000),(562000,13145969,730000,190000),(595000,13063202,769000,175000),(582000,13100308,742000,201000),(721000,12897624,569000,29000)]
@cache
def feasible(g,w,P,m,V):
 al=2 if m else 0
 for a,f,c,d in facets:
  B=w*U**2-g*f*U-a*ln(P)
  if B<2*al*c*h or (1000*V-2074*m)*U**2>2000*B-(1160000+4*d)*al*h*1000:return False
 return True
out=set()
for rg,cg,mg in [(65,6,tuple(range(9,15))),(66,7,tuple(range(10,15))),(67,8,(14,))]:
 for g in [5]:
  wmax=153-rg-(14 if g==5 else 0)
  for m in ((0,) if g==6 else ())+mg:
   for V in ([0] if m==0 else [2*m+2,2*m+3]):
    for w in range(wmax+1):
     if not feasible(g,w,1,m,V):continue
     for z in range(w+1):
      P0=(z+1)**2
      if not feasible(g,w,P0,m,V):break
      for c in range(min(z,cg)+1):
       for j in range(1,160):
        e=max(0,g+j-z);P0e=P0*16**e
        Lbase=max(0,2*e,g+j-c+e,2*(g-c)+j)
        if not feasible(g,w,max(P0e,(c+1)**2*4**Lbase),m,V):break
        for R in range(1,64):
         r=R+15*g-w
         if r<m+c or r>rg or (r==m)!=(c==0) or 32*j<2*R+2 or m and R**m<16*m**m:continue
         D=2*m+2*(w-15*g)+2; D0=max(0,D+2*max(c-j,0))
         if 2*(D0//32)+min(2,D0%32)>(2 if m else 0) or D0>V:continue
         j2=max(0,(2*R+2-j+30)//31)
         L=max(Lbase,2*(g-c)+j+j2,D+2*g-V)
         while feasible(g,w,max(P0e,(c+1)**2*4**L),m,V):
          out.add((rg,cg,g,w,z,j,c,R,L,m,V)); L+=1
print('all relaxed local cells',len(out));print('by g, pure',sorted(Counter((x[2],not x[-2])for x in out).items()))
print('projected g,w,z,j,c,L (pure)',sorted({(g,w,z,j,c,L) for rg,cg,g,w,z,j,c,R,L,m,V in out if not m}))
print('projected g,w,z,j,c,L (mixed)',sorted({(g,w,z,j,c,L) for rg,cg,g,w,z,j,c,R,L,m,V in out if m}))
print('verified candidates',sorted(out));assert len(out)==9 and {(w,z,j,c,L)for rg,cg,g,w,z,j,c,R,L,m,V in out}=={(70,6,1,6,0)}
