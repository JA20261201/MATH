#!/usr/bin/env python3
"""Independent connected-unlabeled simple graph counts.
Burnside over integer partitions of n, then Euler/multiset inversion.
Checks the first enumerator's underlying graph counts, not its signs."""
from itertools import combinations
from math import factorial,comb
from collections import Counter
from pathlib import Path
import re,sys
N=9;M=12
def parts(n,m=1):
    if not n:yield ();return
    for x in range(m,n+1):
        for r in parts(n-x,x):yield (x,)+r
def fixed(n,part):
    perm=[];offset=0
    for p in part:
        perm += [offset+(i+1)%p for i in range(p)];offset+=p
    left=set(combinations(range(n),2));f=[1]+[0]*M
    while left:
        z=min(left);x=z;t=0
        while True:
            left.remove(x);t+=1;x=tuple(sorted(perm[i]for i in x))
            if x==z:break
        for s in range(M,t-1,-1):f[s]+=f[s-t]
    return f
A=[[0]*(M+1)for _ in range(N+1)]
A[0][0]=1
for n in range(1,N+1):
    for p in parts(n):
        den=1
        for z,k in Counter(p).items():den*=z**k*factorial(k)
        w=factorial(n)//den
        for m,c in enumerate(fixed(n,p)):A[n][m]+=w*c
    assert all(x%factorial(n)==0 for x in A[n])
    A[n]=[x//factorial(n)for x in A[n]]
# total graphs form an unordered multiset of connected graphs
product=[[0]*(M+1)for _ in range(N+1)];product[0][0]=1
C=[[0]*(M+1)for _ in range(N+1)]
for n in range(1,N+1):
    C[n]=[A[n][m]-product[n][m]for m in range(M+1)]
    assert min(C[n])>=0
    for m,c in enumerate(C[n]):
        if not c:continue
        P=[[0]*(M+1)for _ in range(N+1)]
        for u in range(N+1):
            for v in range(M+1):
                if not product[u][v]:continue
                for t in range((N-u)//n+1):
                    if v+t*m>M:break
                    P[u+t*n][v+t*m]+=product[u][v]*comb(c+t-1,t)
        product=P
    assert product[n]==A[n]
if len(sys.argv)>1:
    published={int(u):{int(a):int(b)for a,b in re.findall(r'(\d+)/(\d+)',s)}
      for f in sys.argv[1:]for u,s in re.findall(r'n (\d+) simple graphs(.*?) useful forms',Path(f).read_text())}
else:published={}
for n in range(1,N+1):
    want={m:c for m,c in enumerate(C[n])if c}
    if published:assert published[n]==want,(n,published[n],want)
    print(n,sorted(want.items()))
assert len(published) in (0,N)
print('PASS: independent Burnside/multiset graph counts.')
