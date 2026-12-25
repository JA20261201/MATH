"""All actual integer glue lengths and even-factor valuation candidates. No numerical roots/logs."""
import sys,json,hashlib
from pathlib import Path
from fractions import Fraction as Q
from collections import Counter,defaultdict
from functools import cache
p=Path(sys.argv[1] if len(sys.argv)>1 else 'R63/persistent-profiles.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=='4aa4a090542958c3b579146446ba104751e44511250ceae5f79b6fa39c752379'
data=json.loads(p.read_bytes()); assert len(data)==len(set(map(tuple,data)))==3438
s,R,H=6,63,4;S=10**9;K=10**12;l=693147
# B in 10^12 units; W eta in 1e-9 units
rows=[(1295215000,680000,655000,115000,912560,894120),(1314429821,579930,604000,64000,920950,902500),(1314596943,562000,730000,190000,912602,894164),(1306320252,595000,769000,175000,907842,892780),(1310030872,582000,742000,201000,910535,892160),(1289762433,721000,569000,29000,916831,898393)]
@cache
def bounds(r,e0,L,a,m):
 w=R+15*s-r; W=R*e0
 # Upper on ln M and log2 of |p_even(-4)|, assuming even-factor degree <= m
 BB=[w*K-s*f*10000-2*L*x*l for f,x,c,d,k1,k2 in rows]
 M=min(Q(1000*B-k1*W,2000*c*10**6) for B,(f,x,c,d,k1,k2) in zip(BB,rows))
 A=min(2074*m*K+2000*B-(1160000+4*d)*a*l*1000-2*k2*W for B,(f,x,c,d,k1,k2) in zip(BB,rows))
 return M,Q(A,1000*K),Q(4*BB[0],K)
out=Counter(); summary=Counter(); poly=defaultdict(set); evalX=Counter(); maxM=Q(0); maxrad=Q(0); extra=Counter(); maxodd=0; oddex=Counter(); areas=defaultdict(set)
for r,r2,J,vb,al,_,_,_,ah,e0,e1,t0,t1 in data:
 c=r-r2; m=r-J; T=-(-63*t0//S);assert 63*t1//S==T
 assert al==ah==(2 if m else 0); c=r-r2
 assert (4**61)*(r**r)>16**s*R**r
 pair=set()
 for L in range(max(0,20-2*c,10-c),61):
  if 4**L*r**r>16**s*R**r: break
  X=R*e0
  if 4**L*(s*S)**s*(r*S)**r>(16*s*S+X)**s*(R*S-X)**r: break
  V=max(vb,32*H+2*s-2*J-L)
  M,A,D=bounds(r,e0,L,al,m)
  if M<al*Q(l,10**6) or V>A or not m and V>0:continue
  if not m:
   areas[r,r2,'pure'].add(L); pair.add((L,0,0));continue
  assert V>2
  # exactly one even-constant factor with v2(constant)=2, multiplicity one by mod4; remaining factors have odd constant.
  for odd in range(m): # degree of all odd-constant factors
   U=A-Q(2074,1000)*odd
   if U<V: break
   for j in range(V,U.numerator//U.denominator+1):
    if odd==1:
      assert M<Q(24,10) and 2*sum(Q(11,13)**(2*i+1)/(2*i+1) for i in range(20))>Q(24,10)  # ln12>2.4
      # |p(0)|>=4; an odd linear factor other than ±1 would raise this to >=12.
      m1=m-1
      if all((1+(8*(T-u)+m1+D)/(16*m1))**m1 < Q(4**j,16**m1) for u in [-1,1]): continue
    if not odd: # full p: trace T, Schur Gram positive excess bound -> upper S<=m+D. AMGM over squared evaluation
      if (1+(8*T+m+D)/(16*m))**m < Q(4**j,16**m):continue
    if not odd:
     Bnew=Q(153-r)-6*Q('13.14596943')-Q('.562')*2*L*Q('.693147')-Q('.758')*63*e0/10**9
     if Q('2.0445')*m+Q('.18')*T+Q('.286')*Bnew<=j:continue
     maxM=max(maxM,M); maxrad=max(maxrad,D)
     # If any odd multiplier o>=3 survived then so would o=3 in both monotone magnitude bounds.
     # Upper 1/256-bit angular rounding is outward. The maximum squared magnitude is independently bounded by trace AM-GM.
     ub=256*(U-j); upper=ub.numerator//ub.denominator+1
     assert (3**256>2**upper or Q(9*4**j,16**m)>(1+(8*T+m+D)/(16*m))**m)
     extra[r,m,j-2*m,1]+=1; evalX[m,T,j-2*m]+=1
    pair.add((L,j,odd)); poly[r,r2,odd].add((m,j-2*m)); areas[r,r2,'mixed'].add(L)
    maxodd=max(maxodd,odd); oddex[r,odd]+=1
 if pair:
  out[r,r2,'mixed' if m else 'pure']+=1; summary['surviving']+=1
 else: summary['newly_excluded']+=1
print('full records',len(data),'postcheck',dict(summary),'classes',sorted(out.items()))
print('actual L by surviving class',sorted((k,sorted(v))for k,v in areas.items()))
print('possible degrees and v2(p(-4))-2m by (r,r2,odd-degree)', sorted((k,sorted(v)) for k,v in poly.items()))
assert maxM<2 and 2*sum(Q(11,13)**(2*i+1)/(2*i+1) for i in range(20))>2
print('max_M',maxM,'max_positive_square_excess',maxrad,'possible odd multiplier <=', sorted(set(k[-1] for k in extra)))
print('max degree in odd-constant residual factors',maxodd)

print('extra1 m,T',[(m,T,n) for (m,T,e),n in sorted(evalX.items()) if e==3]);assert maxrad<19 and Q(3,4)*5**13<4**15
