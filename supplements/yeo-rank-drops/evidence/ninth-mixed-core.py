"""Exact necessary conditions for the mixed localized q32 F9 case. No external data/code."""
from functools import cache
from fractions import Fraction as Q
from collections import Counter
from math import isqrt
U=10**6; h=693147
assert Q(2,1)*sum(Q(1,3)**k/k for k in range(1,17,2))>Q(h,U)
@cache
def ln(n):
 k=n.bit_length()-1; u=Q(n-2**k,n+2**k)
 return k*h+(2*U*(u+u**3/3+u**5/5)).__floor__()
facets=[(680000,12952150,655000,115000),(579930,13144298,604000,64000),(562000,13145969,730000,190000),(595000,13063202,769000,175000),(582000,13100308,742000,201000),(721000,12897624,569000,29000)]
@cache
def feasible(w,P,m,v):
 for a,f,c,d in facets:
  B=w*U**2-5*f*U-a*ln(P)
  if B<4*c*h or (1000*v-2074*m)*U**2>2000*(B-(1160000+4*d)*h): return False
 return True
def run():
 out=set()
 for rg,cg in [(65,6),(66,7)]:
  for w in range(0,143-5-rg+1):
   # rho=r1-rank of the actual local quotient. z<=w since active columns are nonzero.
   for z in range(w+1):
    for j in range(1,144):
     e=max(0,5+j-z)
     P0=(z+1)**2*16**e
     if not feasible(w,P0,14,30):continue  # v>=2m+2; B_min weakest at largest m
     for c in range(min(cg,z)+1):
      for R in range(64):
       r=R+75-w
       if r>rg or 32*j<2*R+2:continue
       j2=max(0,(2*R+2-j+30)//31)
       for L in range(max(0,2*e,5+j-c+e,2*(5-c)+j+j2),16):
        P=max(P0,(c+1)**2*4**L)
        if not feasible(w,P,14,30):break
        for m in range(10,15):
         if r<m+c or (r==m)!=(c==0):continue
         D=2*m+2*(w-75)+2
         D0=max(0,D+2*max(c-j,0))
         if 2*(D0//32)+min(2,D0%32)>2:continue
         v=max(2*m+2,D0,D+10-L)
         if v>2*m+3 or not feasible(w,P,m,v):continue
         # squared determinant bound R^m >= 16m^m from |p(0)|>=4.
         if R**m<16*m**m: continue
         out.add((rg,w,z,j,c,R,L,m,v))
 print('all local cells',len(out),'projected',sorted({(w,z,j,c,L) for rg,w,z,j,c,R,L,m,v in out}))
 print('R,m,v',sorted({(R,m,v) for rg,w,z,j,c,R,L,m,v in out}))
 assert {(w,z,j,c,L) for rg,w,z,j,c,R,L,m,v in out}=={(70,6,1,6,0)}
 assert not feasible(73,4**16,14,30)
if __name__=='__main__':run()

def packet_check():
 F=Q(13145969,10**6); a=Q(562,1000); c=Q(730,1000)
 # ln(n) and ln 2 are lower bounds. Upper bounds for ln2, ln3 by exact series.
 def upper(n):
  u=Q(n-1,n+1); k=25
  return 2*(sum(u**i/i for i in range(1,k,2))+u**k/k/(1-u*u))
 budget=70-5*F-a*Q(ln(49),U)-4*c*Q(h,U)
 assert budget < Q(60,1000)
 assert 70-5*F-a*Q(ln(55),U)<4*c*Q(h,U)
 assert 1-(a+c)*upper(2)-Q(31720,10**6)*upper(3)>Q(60,1000)
 assert 1-(a+c)/2-Q(69020,10**6)-2*Q(31720,10**6)/3>0
 x,b=Q(26,100),Q(143,100)
 assert Q(60,1000)/Q(912602,10**6)<x*x and 2*(1+x*x/14)<b*b
 assert 3*(7-x*x-b*b-3*b)>(5*x/2)**2
 print('packet bounds PASS')
if __name__=='__main__':packet_check()
