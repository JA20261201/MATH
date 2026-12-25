from itertools import permutations, combinations, product
from random import Random
from collections import Counter
rng=Random(741)
def evaluate(C,d,allsets=True):
 n=len(C); S=tuple(range(n))
 match=lambda R,K: max((sum(abs(C[a][b]) for a,b in zip(R,p)),p) for p in permutations(K))
 M,p=match(S,S); C=[[C[i][j] for j in p] for i in S]
 c=[abs(C[i][i]) for i in S]
 mass=sum(x*x for row in C for x in row); E=mass+n*d*d-2*d*M
 rho=[sum(x*x for x in r) for r in C]; kap=[sum(C[i][j]**2 for i in S) for j in S]
 L=[[c[i]-abs(C[i][j]) for j in S] for i in S]; D=[r[:] for r in L]
 for k in S:
  for i in S:
   for j in S: D[i][j]=min(D[i][j],D[i][k]+D[k][j])
 def b(i,j,D): return rho[i]+kap[j]-C[i][j]**2+d*d-2*d*(c[i]+D[j][i])
 B=[[b(i,j,D) for j in S] for i in S]; sup=max(map(max,B))
 direct=max(b(i,j,L) for i in S for j in S)
 count=0
 if allsets:
  for r in range(1,n+1):
   for I in combinations(S,r):
    R=tuple(i for i in S if i not in I)
    for J in combinations(S,r):
     K=tuple(j for j in S if j not in J)
     m,p=match(R,K)
     sav=E-(sum(C[i][j]**2 for i in R for j in K)+d*d*(n-r)-2*d*m)
     assert sav<=r*sup
     # Full overlap-and-shortest-path bound (arbitrary bijections).
     ub=sum(rho[i] for i in I)+sum(kap[j] for j in J)-sum(C[i][j]**2 for i in I for j in J)+r*d*d-2*d*(sum(c[i] for i in I)+min(sum(D[j][i] for i,j in zip(pi,J)) for pi in permutations(I)))
     assert sav<=ub
     if r==1: assert sav==B[I[0]][J[0]]
     count+=1
 return count,C,max(B[i][i] for i in S),direct,sup,B
N=K=0
for entries in product(range(-1,2),repeat=4):
 C=[entries[:2],entries[2:]]
 for d in (2,4,8):
  k,*_=evaluate(C,d); N+=1; K+=k
for n,num in [(3,400),(4,200),(5,30),(6,3)]:
 for _ in range(num):
  C=[[rng.randint(-4,4)+(4 if i==j else 0) for j in range(n)] for i in range(n)]
  k,*_=evaluate(C,rng.choice((2,4,8))); N+=1; K+=k
print("exact checks",N,K,flush=True)
for z in range(60000):
 n=4; C=[[rng.choice((-2,-1,0,0,0,0,1,2))+(rng.choice((2,3,4)) if i==j else 0) for j in range(n)] for i in range(n)]
 _,aligned,pr,direct,best,B=evaluate(C,4,False)
 if direct<16<=best and min(abs(aligned[i][i]) for i in range(n))>0:
  print("multi-hop witness",aligned,pr,direct,best,B);break
