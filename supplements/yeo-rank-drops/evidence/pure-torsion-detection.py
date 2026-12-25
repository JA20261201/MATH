#!/usr/bin/env python3
"""Detect split pure order-two generators by binary functionals on the actual pure lattice."""
import collections, runpy
from pathlib import Path
from sympy import Matrix,ZZ,eye,zeros
from sympy.matrices.normalforms import smith_normal_decomp
m=runpy.run_path(str(Path(__file__).resolve().with_name("primitive-islands.py")))
host=m["host"];bits=m["bits"];comp=m["comp"];masks=m["bitmasks"];peel=m["peel"]

def auts(H):
 n=len(H); G=[set(j for j,z in enumerate(row) if z) for row in H]
 def enumerate_maps(p,used):
  if len(p)==n:yield p.copy();return
  i=min((j for j in range(n) if j not in p),key=lambda j:(-len(G[j]&p.keys()),j))
  for ip in range(n):
   if ip in used or any((a in G[i])!=(pa in G[ip]) for a,pa in p.items()): continue
   p[i]=ip;used.add(ip);yield from enumerate_maps(p,used);used.remove(ip);del p[i]
 acts=[]
 for p in enumerate_maps({},set()):
  q=[1]+[0]*(n-1); todo=[0]; ok=True
  while todo and ok:
   i=todo.pop()
   for j in G[i]:
    z=q[i]*H[i][j]*H[p[i]][p[j]]
    if q[j] not in (0,z): ok=False;break
    if not q[j]:q[j]=z;todo.append(j)
  if ok:
   assert all(H[i][j]==q[i]*q[j]*H[p[i]][p[j]] for i in range(n) for j in range(n))
   acts.append([1<<p[i] for i in range(n)])
 return acts
def rank2(a):
 rows=[sum((int(a[i,j])%2)<<j for j in range(a.cols)) for i in range(a.rows)]
 basis={}
 for x in rows:
  while x:
   j=x.bit_length()-1
   if j in basis:x^=basis[j]
   else:basis[j]=x;break
 return len(basis)
def test(H,mask):
 n=len(H);O=list(bits(mask));T=list(bits((1<<n)-1-mask));M=Matrix(H)
 X=M.extract(T,O);S=M.extract(O,O)
 d,l,v=smith_normal_decomp(X,domain=ZZ);r=sum(a!=0 for a in d.diagonal());W=v[:,r:]
 if not W.cols:return None
 E=(v.inv()*(2*eye(len(O))+S)*W)[r:,:]
 d,l,v=smith_normal_decomp(E,domain=ZZ); ds=[abs(int(a)) for a in d.diagonal()]; nonunits=[i for i,a in enumerate(ds) if a>1]
 if [ds[i] for i in nonunits]!=[2] or int((W.T*W).det())%2:return None
 w=W*l.inv()[:,nonunits[0]]
 # row functional restricted to W; detects some binary kernel of E precisely if not in row span
 y=w.T*W
 return rank2(E.col_join(y))>rank2(E)
for name,k,expected in (('T',3,41),('T',4,208),('S',14,6636),('S',16,16396)):
 H=host(name,k); HH=[[-x for x in row] for row in H];n=len(H);full=(1<<n)-1;adj=masks(H);acts=auts(H);seen=set();counts=[collections.Counter(),collections.Counter()]
 for M in range(1,full):
  if M in seen or comp(M,adj)!=M:continue
  miss=full^M;mark=peel([adj[i]&miss for i in bits(M)]);rem=miss;bad=False
  while rem:
   g=comp(rem,adj)
   if g&~mark==0:bad=True;break
   rem^=g
  if bad:continue
  orbit={sum(a[i] for i in bits(M)) for a in acts}
  seen.update(orbit)
  for j,h in enumerate((H,HH)):
   counts[j][str(test(h,M))]+=len(orbit)
 assert len(seen)==expected
 assert counts[0]==counts[1]
 print(name,n,counts,flush=True)

# Signed toral cycles with odd singleton gaps (or all-singleton cycles).
# The larger full cycles are controls for the algebra, not minimal examples.
from itertools import product
from random import Random
rng=Random(76)
for k in (5,6,7,8,10,12):
 stats=collections.Counter()
 for i in range(48):
  mask=[rng.choice([1,2]) for _ in range(k)]
  if i>=24 and k%2==0:
   for j in range(0,k,2):
    if rng.randrange(2):mask[j]=3
   if not 3 in mask:mask[0]=3
  H=[[0]*(2*k) for _ in range(2*k)]
  signs=[rng.choice([-1,1]) for _ in range(k)]
  for j in range(k):
   for u,v in product(range(2),repeat=2):
    a,b=2*j+u,2*((j+1)%k)+v
    H[a][b]=H[b][a]=signs[j]*(1-2*v)
  M=sum(x<<(2*j) for j,x in enumerate(mask))
  z=test(H,M)
  if z is not None:assert z==(k%4==2),(k,mask,z)
  stats[str(z)]+=1
 print('toral cycle',k,stats,flush=True)
