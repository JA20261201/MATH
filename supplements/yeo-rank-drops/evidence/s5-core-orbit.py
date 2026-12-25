"""Postprocess all J records by exact all-L and a necessary five-null-component test; q32,s5,R79."""
import json,sys,pathlib,math
from collections import Counter
U=10**12; K=693147
d=pathlib.Path(sys.argv[1]); R=79
# Common scale: F*1e12; a*1e6; alpha charge coefficients*1e6, cross*1e6.
fs=[
 (13236450000000,459100,1080000,928000,1160000,1818000),
 (13144298219000,579930,1208000,920950,1416000,1805000),
 (12952150000000,680000,1310000,912560,1620000,1788240),
 (13145969430000,562000,1460000,912602,1920000,1788328),
 (13063202520000,595000,1538000,907842,1860000,1785560),
 (13100308720000,582000,1484000,910535,1964000,1784320),
 (12897624330000,721000,1138000,916831,1276000,1796786)]
# Lower integer ln2=.693147. Every rational direct/angle comparison additionally
# multiplied by 1000 below; no floating upper, no downward rounding of signed division.
def comp(r,j,ell,e,al):
 m=r-j;W=R*e;w=154-r
 amin=10**20;vmax=10**20
 for f,a,c,kD,ag,kA in fs:
    B=w*U-5*f-2*a*ell*K
    amin=min(amin,(1000*B-kD*W)//(1000*c*K))
    vmax=min(vmax,(2074*m*U+2000*B-1000*ag*al*K-kA*W)//(1000*U))
 return amin,vmax
rows=json.loads((d/'persistent-profiles.json').read_bytes()); nr=len(rows); bins=Counter(); survives=Counter(); cand=set()
for r,b,j,v,alpha,L,need,vc,ac,e,*tail in rows:
 c=r-b; m=r-j; gnum=16**5*R**r; den=r**r
 assert gnum<4**64*den
 if m==0:bins['pure']+=1;continue
 found=accepted=False
 for ell in range(max(0,20-2*c,10-c),64):
    if 4**ell*den>gnum:break
    # eta-refined product, optional but valid (r>=0.66 R).
    if 4**ell*(5*10**9)**5*(r*10**9)**r>(80*10**9+R*e)**5*(R*(10**9-e))**r:break
    lo=max(v,170-2*j-ell)
    a,vhi=comp(r,j,ell,e,alpha)
    if a<alpha or vhi<lo:continue
    if lo>=2 and a<2:continue
    if not (r==R and ell>=10 and lo>0):
     found=True
     # Every offending mixed core needs alpha_core≥2 and Vcore−2mcore≥3.
     # For each facet the angular RHS bound on Vcore-2mcore increases with mcore,
     # so it is weakest when mcore=m, regardless of the actual other factors.
     aa,vv=comp(r,j,ell,e,2)
     if aa>=2 and vv>=2*m+3:
      accepted=True;cand.add((r,b,m,ell,alpha,a,lo,vhi,vv-2*m))
 if not found:bins['actual-L impossible']+=1
 elif not accepted:bins['five-core gap']+=1
 else:bins['open']+=1;survives[r,b]+=1
print('all-J rows',nr,'classes',sorted(bins.items()),'open rank pairs',sorted(survives.items()))
print('projected necessary profiles',len(cand),'largest subset valuation surplus',max((r[-1] for r in cand),default=None))
# Projected candidate count deduplicates interval rows; profiles are NOT constructions.
