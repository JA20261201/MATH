"""Independent all-reserve q32 g=a=4 local one-extra-bit audit. Exact rational relaxations."""
from collections import Counter
from math import isqrt
from functools import cache
from fractions import Fraction as F
U=10**6; ln2=693140
def low_ln(n):
 k=n.bit_length()-1; u=F(n-(1<<k),n+(1<<k))
 return k*ln2+(2*U*(u+u**3/3)).__floor__()
low_ln=cache(low_ln)
def examine(Rmin,Rmax=None):
 total=Counter()
 for w in range(54,73):
  # log(P)<=4log16+r log(R/r)<=4log16+R-r=4log16+w-60.
  # deliberately loose exp bound, using 2<e<3.
  G=(65536*3**(w-60)) if w>=60 else (65536//2**(60-w))
  for p in range(34,w+2):
   z=w+1-p
   for j in range(1,31):
    Rhi=16*j-1 if Rmax is None else min(16*j-1,Rmax)
    if Rhi<Rmin:continue
    if 1000*(3+p+max(j,z-4))+161*(22-p)>=63500:continue
    rhi=Rhi+60-w
    j2=max(0,-(-(2*Rmin+1-j)//31));e=max(0,4+j-z)
    P0=(z+1)**2*16**e
    for c in range(min(z,rhi)+1):
     L=max(0,2*e,4+j-c+e,2*(4-c)+j+j2)
     while 1:
      P=max(P0,4**L*(c+1)**2)
      if P>G:break
      B=(w*U-4*13236450)-4591*low_ln(P)//10000
      Bnew=(w*U-4*13144298)-579930*low_ln(P)//1000000
      B=min(B,Bnew)
      if 2*(B+(60-w)*U)<U:break
      if (w==55 and P>=64)or(w==56 and P>=400):break
      total['Lprofiles']+=1
      lo=max(0,Rmin+60-w) if c==0 else 0
      hi=min(Rhi,rhi-c)
      for m in range(lo,hi+1):
       D=2*m+2*(w-60)+1
       D0=max(0,D+2*max(c-j,0))
       al=2*(D0//32)+min(2,D0%32)
       if Bnew<120*ln2*al//100:break
       if B<108*ln2*al//100:break
       v=max(D0,D+8-L)
       if v*1000*U>2074*m*U+2000*B-1160*ln2*al:continue
       if v*1000*U>2074*m*U+2000*Bnew-1352*ln2*al:continue
       if m==0 and (v or al):continue
       if m and Rhi**m<m**m*4**al:continue
       total['beforetrace']+=1
       if m:
        t=min(isqrt(m*Rhi),p-18)
        if m**m*4**v>(16*m+Rhi+8*t)**m:continue
       total['aftertrace']+=1
       print('OPEN',w,p,j,c,L,m,v,al,P)
      L+=1
 print('R range',Rmin,Rmax,'counts',dict(total))
 assert total['aftertrace']==21
if __name__=='__main__':examine(48)
