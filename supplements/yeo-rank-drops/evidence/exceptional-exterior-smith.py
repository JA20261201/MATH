#!/usr/bin/env python3
"""Exact signed switching, primitive kernels, and Smith invariants; finite host check only."""
import runpy,collections
from pathlib import Path
m=runpy.run_path(str(Path(__file__).resolve().with_name("primitive-islands.py"))); host=m['host']; bits=m['bits']; comp=m['comp']; masks=m['bitmasks']; peel=m['peel']
from sympy import Matrix, ZZ, eye,zeros
from sympy.matrices.normalforms import smith_normal_decomp,smith_normal_form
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
def sig(H,mask):
 n=len(H); O=list(bits(mask)); T=list(bits((1<<n)-1-mask))
 M=Matrix(H);X=M.extract(T,O); S=M.extract(O,O)
 d,l,v=smith_normal_decomp(X,domain=ZZ); r=sum(a!=0 for a in d.diagonal())
 W=v[:,r:]; U=v.inv()*(2*eye(len(O))+S)*W
 assert U[:r,:]==zeros(r,W.cols)
 E=U[r:,:]
 if not E.rows:return (0,(), True)
 diag=list(smith_normal_form(E,domain=ZZ).diagonal())
 return (diag.count(0),tuple(abs(int(a)) for a in diag if abs(a)>1), bool(int((W.T*W).det())%2))
print("Finite signed-host / pure-lattice Smith control. Both overall signs; counts include all unit-peeling survivors.")
for name,k,expected in (('T',3,41),('T',4,208),('S',14,6636),('S',16,16396)):
 H=host(name,k); HH=[[-x for x in row] for row in H];n=len(H);full=(1<<n)-1;adj=masks(H); acts=auts(H)
 seen=set(); counts=[collections.Counter(),collections.Counter()]; norb=0
 for M in range(1,full):
  if M in seen or comp(M,adj)!=M:continue
  miss=full^M; mark=peel([adj[i]&miss for i in bits(M)]);rem=miss
  bad=False
  while rem:
   g=comp(rem,adj)
   if g&~mark==0:bad=True;break
   rem^=g
  if bad:continue
  O=tuple(bits(M)); orbit={sum(a[i] for i in O) for a in acts}
  assert M in orbit and not seen.intersection(orbit)
  seen.update(orbit); norb+=1
  for j,h in enumerate((H,HH)):
   free,ds,split=sig(h,M)
   assert ds in ((),(2,),(4,))
   if ds==(4,):assert name=='T' and k==3 and split
   counts[j][ds,split]+=len(orbit)
 assert len(seen)==expected
 for s,c in enumerate(counts):
  print(name+str(n), 'sign',1-2*s,'switching actions',len(acts),'orbits',norb,'surviving masks',sum(c.values()),'profile/discriminant-odd counts',sorted(c.items()),flush=True)
