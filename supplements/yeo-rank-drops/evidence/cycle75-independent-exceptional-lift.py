#!/usr/bin/env python3
"""Second arithmetic verifier for the finite signed-host table.

Shares explicit host generation, peeling, the signed automorphism/orbit enumeration,
and the use of Smith on the cut (for a primitive integral kernel basis) with
exceptional-exterior-smith.py. Does *not* use Smith on the restricted operator.
Column-nullities over F2 and a mod-four lifting obstruction recover the profile.
For integral E with E^2=4E, 4 kills every torsion class: for an integral y
in its saturated rational image, 4y=Ey. Directions of ker(E mod 2) which
lift to ker(E mod 4) are the kernel of U^T (E V/2) mod 2 for left/right
mod-two kernel bases U,V. Include the rational nullity in both layer counts.
"""
import runpy,collections
from pathlib import Path
m=runpy.run_path(str(Path(__file__).resolve().with_name("primitive-islands.py"))); host=m['host']; bits=m['bits']; comp=m['comp']; masks=m['bitmasks']; peel=m['peel']
from sympy import Matrix, ZZ, eye,zeros
from sympy.matrices.normalforms import smith_normal_decomp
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
def k2(A):
 # exact reduced GF(2) row echelon and column null basis
 A=[list(map(lambda z:int(z)%2,A.row(i))) for i in range(A.rows)] if A.rows else []
 if not A:return Matrix()
 n=len(A[0]);p=[];h=0
 for j in range(n):
  k=next((k for k in range(h,len(A)) if A[k][j]),None)
  if k is None:continue
  A[h],A[k]=A[k],A[h]
  for i in range(len(A)):
   if i!=h and A[i][j]:A[i]=[v^w for v,w in zip(A[i],A[h])]
  p.append(j);h+=1
 free=[i for i in range(n) if i not in p]; out=zeros(n,len(free))
 for l,j in enumerate(free):
  out[j,l]=1
  for i,k in enumerate(p):out[k,l]=A[i][j]
 return out
def sig(H,mask):
 n=len(H); O=list(bits(mask)); T=list(bits((1<<n)-1-mask))
 M=Matrix(H);X=M.extract(T,O); S=M.extract(O,O)
 d,l,v=smith_normal_decomp(X,domain=ZZ); assert l*X*v==d and abs(v.det())==1
 r=X.rank(); W=v[:,r:]; assert X*W==zeros(X.rows,W.cols)
 if not W.cols:return (0,(),True)
 G=W.T*W
 E=G.inv()*W.T*(2*eye(len(O))+S)*W
 assert all(a.q==1 for a in E) and E*E==4*E
 g=E.cols-E.rank(); rv=k2(E); lv=k2(E.T); z2=rv.cols
 if not z2:return 0,(),bool(int(G.det())%2)
 D=lv.T*(E*rv/2); assert all(z.q==1 for z in D)
 z4=k2(D).cols
 assert z2>=z4>=g
 return g,tuple([2]*(z2-z4)+[4]*(z4-g)),bool(int(G.det())%2)
print("Independent GF(2) / mod-4 arithmetic on the primitive kernel; signed-host mask enumeration shared.")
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
