#!/usr/bin/env python3
"""Independent generator-free binary torsion check. Host/mask/orbit and kernel basis method shared."""
from pathlib import Path
from collections import Counter
import sympy as sp
from sympy.matrices.normalforms import smith_normal_decomp
from sympy import ZZ
helper=Path(__file__).with_name('pure-torsion-detection.py'); env={'__file__':str(helper)}
exec(compile(helper.read_text().split('for name,k,expected in')[0],str(helper),'exec'),env)
host,bits,comp,masks,peel,auts=(env[s] for s in ('host','bits','comp','masks','peel','auts'))
def null2(E):
 # Construct right kernel vectors by eliminating the columns with recorded dependencies.
 piv={}; dep=[]
 for j in range(E.cols):
  v=sum((int(E[i,j])&1)<<i for i in range(E.rows)); w=1<<j
  while v and (i:=v.bit_length()-1) in piv:
   vi,wi=piv[i]; v^=vi;w^=wi
  if v:piv[v.bit_length()-1]=v,w
  else:dep.append(sp.Matrix([w>>i&1 for i in range(E.cols)]))
 return dep

def test(X,C):
 d,l,v=smith_normal_decomp(X,domain=ZZ); r=sum(x!=0 for x in d.diagonal()); W=v[:,r:]
 if W.cols==0:return None
 E0=v.inv()*C*W; E=E0[r:,:]; assert all(z==0 for z in E0[:r,:]); K=null2(E); G=W.T*W
 assert E*E==4*E
 if G.det()%2 or len(K)==W.cols-E.trace()/4:return None
 assert len(K)==W.cols-E.trace()/4+1
 for a in K:
  h=E*a/2; assert all(z.is_integer for z in h)
  d=G*h
  if any((b.dot(d)%2) for b in K):return True
 return False
for name,k,expected,detected,nondetected in [('S',14,6636,98,21),('T',3,41,0,3),('T',4,208,0,72),('S',16,16396,0,852)]:
 H=host(name,k); n=len(H);full=(1<<n)-1;adj=masks(H);acts=auts(H);seen=set();cs=[Counter(),Counter()];M=sp.Matrix(H)
 for m in range(1,full):
  if m in seen or comp(m,adj)!=m:continue
  miss=full^m;mark=peel([adj[i]&miss for i in bits(m)]); rem=miss;bad=False
  while rem:
   g=comp(rem,adj)
   if g&~mark==0:bad=True;break
   rem^=g
  if bad:continue
  orb={sum(a[i] for i in bits(m)) for a in acts};seen.update(orb)
  sh=list(bits(m)); sm=list(bits(miss)); X=M.extract(sm,sh); S=M.extract(sh,sh)
  for j,sg in enumerate([1,-1]):cs[j][test(X,2*sp.eye(len(sh))+sg*S)]+=len(orb)
 assert len(seen)==expected and cs[0]==cs[1] and cs[0][True]==detected and cs[0][False]==nondetected
 print(name,n,'masks per sign',expected,'half-image detection per sign',cs[0][True],'not detected',cs[0][False],flush=True)
