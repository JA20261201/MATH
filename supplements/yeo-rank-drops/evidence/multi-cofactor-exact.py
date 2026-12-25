#!/usr/bin/env python3
"""Exact flag construction and determinant checks; finite support evidence, not global proof."""
from random import Random
from fractions import Fraction
from sympy import Matrix, eye, zeros
rng=Random(67477)
def connected(A):
    n=A.rows;seen={0};front=[0]
    while front:
        i=front.pop()
        for j in range(n):
            if j not in seen and (A[i,j]!=0 or A[j,i]!=0):
                seen.add(j);front.append(j)
    return len(seen)==n
def scc(A,S):
    reach={}
    for i in S:
        seen={i};front=[i]
        while front:
            j=front.pop()
            for k in S:
                if k not in seen and A[j,k]!=0:
                    seen.add(k);front.append(k)
        reach[i]=seen
    rem=set(S);blocks=[]
    while rem:
        i=min(rem);B=sorted(j for j in rem if j in reach[i] and i in reach[j]);blocks.append(B);rem-=set(B)
    return blocks
def flag(A,d):
    n=A.rows;C=d*eye(n)+A;g=n-C.rank()
    assert connected(A) and g>=1
    if g==n:return  # rank-zero minor convention, separately obvious.
    L=Matrix.hstack(*C.T.nullspace());I=[];D=A.copy();removed=0
    for t in range(g):
        # pick an original left-null vector annihilating earlier row evaluations.
        coeff=Matrix([[L[i,j] for j in range(g)] for i in I]).nullspace()[0] if I else eye(g)[:,0]
        v=L*coeff
        assert v.T*(d*eye(n)+D)==zeros(1,n) and all(v[i]==0 for i in I)
        S=[i for i in range(n) if v[i]!=0]
        B=next(B for B in scc(D,S) if (d*eye(len(B))+D.extract(B,B)).det()==0)
        i=next(i for i in B if sum(abs(D[i,j]) for j in B)>=d)
        assert i not in I
        removed+=sum(abs(D[i,j]) for j in B)
        for j in B:D[i,j]=0
        I.append(i);assert connected(D)
    assert removed>=d*g and L.extract(I,list(range(g))).rank()==g
    R=[i for i in range(n) if i not in I]
    sub=C[R,:];assert sub.rank()==n-g
    cols=list(sub.rref()[1]);assert len(cols)==n-g
    minor=abs(sub[:,cols].det());assert minor>=1
    # The chosen tree avoids all removed entries; find a spanning tree of the final graph.
    seen={0};edges=[]
    while len(seen)<n:
        i,j=next((i,j) for i in seen for j in range(n) if j not in seen and (D[i,j]!=0 or D[j,i]!=0))
        edges.append((i,j) if D[i,j]!=0 else (j,i));seen.add(j)
    assert len(edges)==n-1 and all(D[i,j]==A[i,j]!=0 for i,j in edges)
    E=sum(int(x)**2 for x in A);p=E-n+1
    assert E>=sum(abs(x) for x in A) and p>=removed
    # Exact rational bound with the stronger actual removed total, then dg.
    bound=Fraction(d**(n-g))*Fraction(d+1,d)**(p-removed)
    assert minor<=bound
    assert minor<=Fraction(d**(n-g))*Fraction(d+1,d)**(p-d*g)
    return g,removed
count=multi=0
for d in [2,4,8]:
 for n in range(2,9):
  for g0 in range(1,n):
   for trial in range(6):
    if trial%2:
        # noncoordinate nullspace from rectangular factorization
        F=Matrix(n,n-g0,[rng.choice([-2,-1,0,1,2]) for _ in range(n*(n-g0))])
        G=Matrix(n-g0,n,[rng.choice([-2,-1,0,1,2]) for _ in range(n*(n-g0))])
        A=F*G-d*eye(n)
    else:
        # prescribed zero rows in C, with incoming edges to retain connectivity
        C=zeros(n)
        for i in range(g0,n):
            for j in range(n): C[i,j]=rng.choice([-2,-1,0,1,2])
        for j in range(n-1): C[n-1,j]=1
        A=C-d*eye(n)
    if connected(A) and (d*eye(n)+A).rank()<n:
        ans=flag(A,d)
        if ans:count+=1;multi+=ans[0]>1
print('exact connected singular omitted-row flags',count,'multiple nullity',multi)
# Strict path extension comparisons (logarithms encoded by integer powers).
assert 9**52<8**55 and 33**986<32**995
assert 5**4<4**5 and 5**5<4**6
print('d8 path length 57, d32 path length 1009, q33 nullity ratio <8: exact integer comparisons PASS')
