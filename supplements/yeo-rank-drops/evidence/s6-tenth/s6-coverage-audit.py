"""Open-cell paper trail and independent integer start-domain and witness bookkeeping."""
import json,sys,hashlib
from pathlib import Path
from math import isqrt
from collections import defaultdict,Counter
d=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
def load(p):return json.loads(p.read_bytes())
def box(b):return tuple(tuple(map(int,t)) for t in b)
for R in (61,62,63):
 rd=d/f'R{R}'; seed=load(rd/'seed.log');ref=load(rd/'refine.log')
 bases={box(b) for b in load(rd/f'bad{R}.json')}; cells={box(b)for b in load(rd/f'persistent-open{R}.json')}
 N=sum(2*isqrt(R*y)+1 for x in range(7*R//10+1,R+11) for y in range(9*R//20+1,x+1))
 assert seed['roots']==N and seed['visits']==N+2*seed['splits'] and seed['pending']+seed['leaves']==N+seed['splits']
 assert len(bases)==seed['pending']==ref['roots'] and ref['visits']==len(bases)+2*ref['splits']
 assert len(cells)==ref['pending']==ref['roots']+ref['splits']-ref['leaves']
 if R<=62:
  A=load(rd/'ind.log')
  assert A['roots']==N and A['pending']==len(cells)==0 and A['visits']==N+2*A['splits'] and A['leaves']==N+A['splits']
 S=10**9
 irat=lambda x:(x*S//R,-(-x*S//R))
 roots=defaultdict(list)
 for x,y,e,t in bases: roots[x,y,t].append(e)
 for x,y,e,t in cells:
  assert e[1]-e[0]<100000 and any(p[0]<=e[0]<=e[1]<=p[1] for p in roots[x,y,t])
 rows=load(rd/'persistent-profiles.json'); assert len(rows)==len(set(map(tuple,rows)))
 Jby=defaultdict(set)
 for r,r2,J,V,a,L,vmin,vmax,acap,e0,e1,t0,t1 in rows:
  b=irat(r),irat(r2),(e0,e1),(t0,t1)
  assert J not in Jby[b];Jby[b].add(J)
  assert a==acap==(0 if J==r else 2)
  assert -(-R*t0//S)==R*t1//S and 0<=vmin<=vmax
 assert set(Jby)==cells
 print('complete integer roots, seed open, refined open, J records:',R,N,len(bases),len(cells),len(rows))
 if R==63:
  print('classes:',sorted(Counter((r,r2,'mixed' if J<r else 'pure') for r,r2,J,*_ in rows).items()))
