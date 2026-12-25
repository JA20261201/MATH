from collections import defaultdict,Counter
import json, pathlib, math, sys
p=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(__file__).resolve().parent
def load(n):return json.loads((p/n).read_bytes())
S=10**9;R=63
def irat(v):return (v*S//R,-(-v*S//R))
boxes=load('persistent-open63.json'); rows=load('persistent-profiles.json'); parents=load('bad63.json')
def ff(b):return tuple(tuple(map(int,x)) for x in b)
bs={ff(b):[] for b in boxes}; ps={ff(b) for b in parents}
assert len(bs)==len(boxes)==632 and len(ps)==195
assert len(rows)==len(set(map(tuple,rows)))==1218
for b in bs:
 x,y,e,t=b
 assert e[1]-e[0]<100000 and any(x==px and y==py and t==pt and pe[0]<=e[0]<=e[1]<=pe[1] for px,py,pe,pt in ps)
for row in rows:
 r,s,j,v,a,L,vmin,vcap,acap,e,f,t,u=row; k=irat(r),irat(s),(e,f),(t,u); bs[k].append(j)
 assert a==acap and vmin>=v and v<=vcap
 m=r-j
 if r==j:
  assert s==60 and r in (65,66) and a==0 and v==0 and vmin==0
 else:
  assert s==59 and r in (65,66) and a==2 and 2*m+2==vmin and 0<=vcap-vmin<=1
assert all(len(js)==len(set(js))>0 for js in bs.values())
for R in (61,62,63):
 roots=sum(2*math.isqrt(R*r2)+1 for r in range(7*R//10+1,R+9) for r2 in range(9*R//20+1,r+1))
 rep=next(json.loads(line) for line in (p/'q32-ninth-s5-through-62.log').read_text().splitlines() if json.loads(line)['R']==R) if R<63 else load('q32-ninth-final-seed.log');assert rep['roots']==roots and roots+rep['splits']*2==rep['visits'] and roots+rep['splits']==rep['pending']+rep['leaves']
 print('exact integer roots',R,roots)
print('profile counts',dict(sorted(Counter((a[0],a[1],a[2]) for a in rows).items())));print('intervals',len(bs),'witnesses',len(rows))
