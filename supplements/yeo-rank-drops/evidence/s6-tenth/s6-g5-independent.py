"""A direct cap-first enumeration with local cofactor/trace disabled; no production code imports."""
from fractions import Fraction as F
from functools import cache
from math import isqrt
D=lambda x:F(str(x))
def ll(x):
    u=F(x-1,x+1)
    return 2*sum(u**k/k for k in range(1,18,2))
l2=ll(2)
@cache
def log(y):
    k=y.bit_length()-1
    return k*l2+ll(F(y,1<<k))
facets=[tuple(map(D,f)) for f in [('12.95215','.68','.655','.115'),('13.144298219','.579930','.604','.064'),('13.14596943','.562','.730','.190'),('13.06320252','.595','.769','.175'),('13.10030872','.582','.742','.201'),('12.89762433','.721','.569','.029')]]
@cache
def cap(w,m,V):
 # Each upper logarithm of Gram norm is rational; choose cap by monotone
 # lower log on integer P, with no external initial max glue parameter.
 u=min(min((w-5*f-4*c*l2)/a,(w-5*f+((D('2.074')*m-V)/2)-(D('1.16')+4*d)*l2)/a) for f,a,c,d in facets)
 if u<0:return 0
 l,h=1,2
 while log(h)<=u: h*=2
 while h-l>1:
  n=(l+h)//2
  if log(n)<=u:l=n
  else:h=n
 return l
out=set()
for rg,cg in [(65,6),(66,7),(67,8)]:
 for m in ([14] if rg==67 else range(9 if rg==65 else 10,15)): # relaxed in rg=66 degree 10
  for V in [2*m+2,2*m+3]:
   for w in range(140-rg):
    G=cap(w,m,V)
    if not G:continue
    for z in range(min(w,isqrt(G)-1)+1):
     for c in range(min(z,cg)+1):
      for R in range(64):
       r=R+75-w
       if not m+c<=r<=rg or ((r==m)!=(c==0)) or R**m<16*m**m:continue
       S=2*R+2;J=r-m
       for j in range((S+31)//32,160):
        e=max(0,5+j-z)
        if (z+1)**2*16**e>G:break
        j2=max(0,(S-j+30)//31)
        lo=max(0,2*e,5+j-c+e,10-2*c+j+j2,S-2*J+10-V)
        if (c+1)**2*4**lo>G:continue
        D0=max(0,S-2*J+2*max(0,c-j))
        if D0>V or 2*(D0//32)+min(2,D0%32)>2:continue
        L=lo
        while (c+1)**2*4**L<=G:
         out.add((rg,m,V,R,w,z,c,j,L));L+=1
print(sorted(out)); assert len(out)==9; assert {(w,z,c,j,L) for _,_,_,_,w,z,c,j,L in out}=={(70,6,6,1,0)}
