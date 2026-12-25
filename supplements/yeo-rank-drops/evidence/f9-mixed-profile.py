"""Exact arithmetic postprocessing for q32, s=5, H=4, R=63. Python stdlib.
Usage: python f9-mixed-profile.py persistent-profiles.json
Each arithmetic field is parsed as an integer. See the proof for all inequalities.
"""
import json, sys, hashlib
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter

path=Path(sys.argv[1])
data=path.read_bytes()
assert hashlib.sha256(data).hexdigest()=='e969c9cbab4f015512ba056a91b9671339626d752089d88dabb5513ab75cdb89'
A=json.loads(data)
assert len(A)==1218 and len(set(map(tuple,A)))==1218
ell=Q('0.693147') # certified lower bound for ln 2 used in source
rows=[
('12.95215','.68','.655','.115','.91256','.89412'),
('13.144298219','.579930','.604','.064','.92095','.90250'),
('13.14596943','.562','.730','.190','.912602','.894164'),
('13.06320252','.595','.769','.175','.907842','.892780'),
('13.10030872','.582','.742','.201','.910535','.892160'),
('12.89762433','.721','.569','.029','.916831','.898393')]
rows=[[Q(t) for t in row] for row in rows]
cnt=Counter(); counts=Counter(); by_e=Counter(); excess=[]; mah=[]; rad=[]
for r,r2,J,vpack,amin,reported_L,reported_vmin,reported_cap,amax,e0,e1,t0,t1 in A:
 c=r-r2;m=r-J;W=Q(63*e0,10**9)
 cnt[r,r2,'mixed' if m else 'nil']+=1
 if not m:continue
 assert (r,r2) in [(65,59),(66,59)] and 10<=m<=14 and amin==2 and amax==2
 assert (4**31)*(r**r)>16**5*63**r # AM--GM excludes L>=31
 valid=[]
 for L in range(max(0,18-2*c,9-c),31):
  vmin=max(vpack,138-2*J-L)
  B=lambda F,a:138-r-5*F-2*L*a*ell
  Mhi=min((B(F,a)-k1*W)/(2*C) for F,a,C,D,k1,k2 in rows)
  if Mhi<2*ell: continue
  U=min(Q('2.074')*m+2*(B(F,a)-k2*W)-(Q('1.16')+4*D)*ell*2 for F,a,C,D,k1,k2 in rows)
  if U<vmin:continue
  assert L==(6 if r==65 else 4) and vmin==2*m+2
  assert U-vmin<Q('1.544') and Mhi<Q('1.763') and B(*rows[0][:2])<Q('3.47')
  # 1.544<log_2(3), and 1.763<log(6), validated below.
  if U-vmin>=1:
   assert (m in (13,14) and (63*t0 + 10**9 - 1)//10**9==63*t1//10**9==6)
   assert (1+(48+m+4*Q('3.47'))/(16*m))**m<64
  valid.append(L);excess.append(U-vmin);mah.append(Mhi);rad.append(B(*rows[0][:2]))
  counts[r,m]+=1;by_e[(r,int(U-vmin>=1))]+=1
 assert len(valid)==1
assert cnt=={(65,59,'mixed'):626,(66,59,'mixed'):478,(65,60,'nil'):91,(66,60,'nil'):23}
assert 2**1544<3**1000
def ln_lb(x,N=50):
 y=Q(x-1,x+1); return 2*sum(y**(2*j+1)/(2*j+1) for j in range(N))
assert ln_lb(6)>Q('1.763') and 4*ln_lb(4)>Q('3.47') and ln_lb(2)>ell
print('full profiles:',len(A), 'mixed:',sum(counts.values()), 'nil:',sum(v for (r,r2,k),v in cnt.items() if k=='nil'))
print('four rank pairs:',dict(sorted(cnt.items())))
print('degree counts:',dict(sorted(counts.items())))
print('possible extra valuation totals (r,extra-possible):',dict(sorted(by_e.items())))
print('maximum rational majorants for log2|p(-4)|-(2m+2), ln Mahler, radius budget:',max(excess),max(mah),max(rad))
