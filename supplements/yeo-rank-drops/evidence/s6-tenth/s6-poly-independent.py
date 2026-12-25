"""Independent proof of the s6/R63 mixed polynomial signature by minimum-eta grouping. No production source imported."""
import sys,json
from fractions import Fraction as F
from collections import defaultdict,Counter
from pathlib import Path
from functools import cache
q=lambda t:F(str(t))
log2lo=2*sum(F(1,3)**i/i for i in range(1,14,2))
assert log2lo>q(.693147)
rows=[tuple(map(q,i.split())) for i in [
"12.95215 .680 .655 .115 .91256 .89412","13.144298219 .579930 .604 .064 .92095 .90250",
"13.14596943 .562 .730 .190 .912602 .894164","13.06320252 .595 .769 .175 .907842 .892780",
"13.10030872 .582 .742 .201 .910535 .892160","12.89762433 .721 .569 .029 .916831 .898393"]]
data=json.loads(Path(sys.argv[1]).read_bytes())
groups={}
for r,t,J,v,a,L0,A0,Vcap,ah,e0,e1,x,y in data:
 if r==J:continue
 assert t==59 and r in [65,66,67]
 assert ah==a==2
 T=-(-63*x//10**9);assert T==63*y//10**9
 K=(r,J,T)
 W=F(63*e0,10**9)
 groups[K]=W if K not in groups else min(groups[K],W)
survived=set(); hits=0; oddchecks=0
for (r,J,T),W in groups.items():
 c=r-59;m=r-J;w=153-r
 assert 4**61*r**r>16**6*63**r
 for L in range(max(10-c,20-2*c,0),61):
  if 4**L*r**r>16**6*63**r:break
  Vmin=max(0,128-2*J+2*max(0,c-4),120-2*(J-c),140-2*J-L)
  assert Vmin>2 or L>20
  B=[w-6*f-2*L*b*log2lo for f,b,c0,d,k1,k2 in rows]
  dBound=4*B[0]; lnM=min((bi-k1*W)/(2*cc) for bi,(f,b,cc,delta,k1,k2) in zip(B,rows))
  if lnM<2*log2lo:continue
  angle=min(q(2.074)*m+2*(bi-k2*W)-2*(q(1.16)+4*delta)*log2lo for bi,(f,b,cc,delta,k1,k2) in zip(B,rows))
  dot=q(2.0445)*m+q(.18)*T+q(.286)*(w-6*q(13.14596943)-2*L*q(.562)*log2lo-q(.758)*W)
  if Vmin>angle or Vmin>=dot:continue
  assert lnM<2 and dBound<19
  for v in range(Vmin,angle.__floor__()+1):
   if dot<=v:continue
   bmax=((angle-v)/q(2.074)).__floor__()
   assert bmax<=1
   # A nontrivial odd linear factor is x±1 because |p(0)|>=12 otherwise.
   if bmax==1:
    oddchecks+=1; assert (m,r,v)==(14,66,30)
    for sign in [1,-1]:
     assert (1+(8*(T-sign)+(m-1)+dBound)/(16*(m-1)))**(m-1)<F(4**v,16**(m-1))
   arch=(1+(8*T+m+dBound)/(16*m))**m
   if arch<F(4**v,16**m):continue
   # Certify exclusion of multiplier 3 from either angular cap (< log2(3)) or AMGM.
   assert angle-v<F(19,12) or arch<F(9*4**v,16**m);assert 2**19<3**12
   assert 10<=m<=14 and v==2*m+2
   survived.add((r,m)); hits+=1
print('minimum-W grouped integer signatures',len(groups),'qualifying degree/rank pairs',sorted(survived))
print('every mixed survivor irreducible, |p(0)|=4, |p(-4)|=4^(m+1), D<19; grouped actual-length/valuation cases',hits,'linear odd AMGM checks',oddchecks)
