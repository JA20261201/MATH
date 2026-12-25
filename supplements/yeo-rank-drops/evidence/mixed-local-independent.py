"""Independent integer envelope for the strong g=5 core of the final F9 branch.
All integer spectral profiles compatible with the corrected global cover must
be included. Does not rely on trace or on AMGM for Gram upper.
"""
from fractions import Fraction as F
from functools import cache
from math import isqrt
from collections import Counter
U=10**8
LN2=69314718  # < 1e8 ln2
@cache
def lnlo(P):
    k=P.bit_length()-1
    # log(P/2^k) >= 2 (t+t^3/3), t=(P-2^k)/(P+2^k)
    t=F(P-2**k,P+2**k)
    return k*LN2+(2*U*(t+t**3/3)).__floor__()
# F16 lower at scale U; a,c,delta similarly. Mid F16 rounded down from nine places.
rows=[(1295215000,68000000,65500000,11500000),
      (1314429821,57993000,60400000,6400000),
      (1314596943,56200000,73000000,19000000),
      (1306320252,59500000,76900000,17500000),
      (1310030872,58200000,74200000,20100000),
      (1289762433,72100000,56900000,2900000)]
@cache
def feasible_gram(w,P,m,V):
    # alpha=2; no cross-energy penalty.
    for f,a,c,delta in rows:
        B=w*U-5*f-a*lnlo(P)//U
        if B*U<4*c*LN2: return False
        if V*1000*U*U>2074*m*U*U+2000*B*U-2000*(116000000+4*delta)*LN2:return False
    return True
@cache
def minP(w,m,V):
    # B decreases in P, so use this exact monotone test.
    return feasible_gram(w,1,m,V)
surv=set(); counts=Counter()
# Over-enlarge global tuples by e=0,1 for each m, even when e1 is already excluded.
for rg,cg,mmin in [(65,6,10),(66,7,11)]:
 for m in range(mmin,15):
  for V in (2*m+2,2*m+3):
   for w in range(67,139-rg): # wglobal=138-rg inclusive
    if not minP(w,m,V):continue
    for p in range(42,w+2):
     z=w+1-p
     for j in range(1,37):
      # Strictly weakened normalized cofactor inequality at x=2
      if 1000*(4+p+max(j,z-5))+161*(27-p)>=79000:continue
      e=max(0,5+j-z);P0=(z+1)**2*16**e
      if not feasible_gram(w,P0,m,V):continue
      for R in range(max(1,m+w-75),min(63,16*j-1)+1):
       r=R+75-w
       if not m<=r<=rg:continue
       j2=max(0,(2*R+2-j+30)//31)
       for c in range(min(cg,z,r-m)+1):
        if (r>m)!=(c>0):continue
        L=max(0,2*e,5+j-c+e,10-2*c+j+j2)
        while True:
         P=max(P0,(c+1)**2*4**L)
         if not feasible_gram(w,P,m,V):break
         D=2*m+2*(w-75)+2
         D0=max(0,D+2*max(0,c-j))
         alpha=2*(D0//32)+min(2,D0%32)
         if alpha<=2 and V>=max(D0,D+10-L):
          counts['gram_packet']+=1
          # Schur lower via residual determinant; no use of trace.
          if R**m>=16*m**m:
           surv.add((rg,cg,m,V,R,w,p,j,c,L))
         L+=1
print(dict(counts),'survivors',len(surv))
print('local structures',sorted(set((w,p,j,c,L) for _,_,_,_,_,w,p,j,c,L in surv)))
print('local energy range', sorted(set(a[4] for a in surv)))
print('rows',sorted(surv))
