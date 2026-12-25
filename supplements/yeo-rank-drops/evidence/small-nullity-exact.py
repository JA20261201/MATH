from itertools import combinations
from random import Random
from math import gcd
import sympy as sy
R=Random(69024)
def det(rows):
 if len(rows)==2:return rows[0][0]*rows[1][1]-rows[1][0]*rows[0][1]
 (a,b,c),(d,e,f),(h,i,j)=rows
 return a*(e*j-f*i)-b*(d*j-f*h)+c*(d*i-e*h)
def run(types):
 g=len(types[0]); W=[v for v in types for _ in range(4)]; n=len(W)
 # All identity directions occur: column lattice W is saturated.
 K=sy.Matrix(W)
 B=[(J,abs(det([W[j] for j in J]))) for J in combinations(range(n),g)]
 B=[(J,D) for J,D in B if D]; Dmax=max(D for J,D in B)
 assert all(tuple(int(i==j) for i in range(g)) in types for j in range(g))
 # Short W-preserving signed insertions: swaps of twin coordinates, and lifted relations of direction types.
 rel=[[(j,int(x)) for j,x in enumerate(v) if x] for v in sy.Matrix(types).T.nullspace()]
 trials=0; flags=0; lowest=None
 for rep in range(4):
  A=[[-int(i//4==j//4) for j in range(n)] for i in range(n)]
  for _ in range(n*50):
   i=R.randrange(n); sg=R.choice([-1,1])
   if R.randrange(3): L=[(4*j+R.randrange(4),k*sg) for j,k in R.choice(rel)]
   else:
    base=4*R.randrange(len(types)); u,v=R.sample(range(4),2); L=[(base+u,1),(base+v,-1)]
   if all(abs(A[i][j]+k)<=1 for j,k in L):
    for j,k in L:A[i][j]+=k
  C=4*sy.eye(n)+sy.Matrix(A);assert C*K==sy.zeros(n,g)
  # Exact right nullity, left chart validity. No modular or numerical rank check.
  l=C.T.nullspace();assert len(l)==g
  L=sy.Matrix.hstack(*l)
  edges=[(i,j) for i in range(n) for j in range(n) if A[i][j]]
  for _ in range(15):
   I=tuple(sorted(R.sample(range(n),g)))
   if det([tuple(L[i,:]) for i in I])==0:continue
   parent=list(range(n)); tr=set()
   def find(x):
    while x!=parent[x]: x,parent[x]=parent[x],parent[parent[x]]
    return x
   for i,j in sorted(edges,key=lambda e:e[0] in I):
    x,y=find(i),find(j)
    if x!=y:parent[x]=y;tr.add((i,j))
   assert len(tr)==n-1
   residual=set(edges)-tr; k=sum(i in I for i,j in residual)
   if k<4*g:continue
   flags+=1
   t=[sum((i,j) in residual and i not in I for i in range(n)) for j in range(n)]
   target=12 if g==2 else 16
   # Stronger full resource 12 at g2; sufficient resource 16 at g3.
   cert=False; value=0
   for J,D in B:
    raw=k+sum(t[j] for j in J); deficit=max(target-raw,0)
    cert |= D*4**deficit>=5**deficit
    value=max(value,raw)
   assert cert
   lowest=value if lowest is None else min(lowest,value)
  trials+=1
 return (g,n,Dmax,trials,flags,lowest)
for ty in [
 [(1,0),(0,1),(1,1)],
 [(1,0),(0,1),(1,1),(1,-1)],
 [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1)],
 [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1)],
 ]:
 print("g,n,max right height, matrices, flags, least best raw saving:",*run(ty))
# Exhaust signed-unit 3-heavy/2-light equality skeleton: count four directed edges chosen from lights into 3 heavy columns, exactly two per row, forming a tree.
opts=list(combinations(range(3),2)); count=0
for x in opts:
 for y in opts:
  if set(x)|set(y)!=set(range(3)):continue
  assert max(sum(c in z for z in (x,y)) for c in range(3))>=2
  assert 15+max(sum(c in z for z in (x,y)) for c in range(3))-4>=13
  count+=1
print("exceptional 3-heavy/2-light spanning-tree supports:",count)
# Exhaust possible low-branch index patterns up to s=200 as a regression only.
# The accompanying proof supplies the monotone tails; the finite test is not the proof.
from collections import Counter
for g in (2,3):
 ct=Counter()
 for s in range(1,201):
  for m in range(s+1):
   if (m and s+m<8) or (not m and s<4):continue
   bound=(4*(s+m-g-min(g,m))-2*(s-1)) if m else 4*(s-g)-(s-1)
   if g==2: assert bound>s-m
   if g==3:
    assert bound>0 or (s,m)==(5,3)
    bound_excl=4*(s+m-2-min(2,m))-(2 if m else 1)*(s-1)
    assert bound_excl>s-m
   ct["heavy" if m else "flat"]+=1
 print("bounded weighted index checks g=",g,dict(ct))
