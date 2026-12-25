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

from functools import lru_cache
from math import prod
from sympy.matrices.normalforms import smith_normal_form
from sympy import ZZ, diag

def dual_flag(A,d):
    n=A.rows;C=d*eye(n)+A;g=n-C.rank()
    assert connected(A) and g>=1
    if g==n:return None
    L=Matrix.hstack(*C.T.nullspace());K=Matrix.hstack(*C.nullspace());I=[];J=[];D=A.copy();removed=0
    for t in range(g):
        coeff=L.extract(I,list(range(g))).nullspace()[0] if I else eye(g)[:,0]
        v=L*coeff
        assert v.T*(d*eye(n)+D)==zeros(1,n) and all(v[i]==0 for i in I)
        S=[i for i in range(n) if v[i]!=0]
        B=next(B for B in scc(D,S) if (d*eye(len(B))+D.extract(B,B)).det()==0)
        i=next(i for i in B if sum(abs(D[i,j]) for j in B)>=d)
        assert i not in I;removed+=sum(abs(D[i,j]) for j in B)
        for j in B:D[i,j]=0
        I.append(i);assert connected(D)
    assert L.extract(I,list(range(g))).rank()==g and removed>=d*g
    rho=K.extract(I,list(range(g))).rank()
    for t in range(g-rho):
        coeff=K.extract(I+J,list(range(g))).nullspace()[0]
        v=K*coeff
        assert C*v==zeros(n,1) and all(v[i]==0 for i in I+J)
        S=[i for i in range(n) if v[i]!=0]
        assert (d*eye(n)+D).extract(S,S)*v.extract(S,[0])==zeros(len(S),1)
        B=next(B for B in scc(D,S) if (d*eye(len(B))+D.extract(B,B)).det()==0)
        j=next(j for j in B if sum(abs(D[i,j]) for i in B)>=d)
        assert j not in I+J and all(i not in I for i in B)
        removed+=sum(abs(D[i,j]) for i in B)
        for i in B:D[i,j]=0
        J.append(j);assert connected(D)
    assert len(J)==g-rho and K.extract(J,list(range(g))).rank()==len(J)
    assert removed>=d*(2*g-rho)
    # Extend the independent right evaluations to a complete right-kernel coordinate basis.
    for j in range(n):
        if len(J)==g:break
        if j not in J and K.extract(J+[j],list(range(g))).rank()>len(J):J.append(j)
    assert len(J)==g
    rows=[i for i in range(n) if i not in I];cols=[j for j in range(n) if j not in J]
    minor=abs(C.extract(rows,cols).det());assert minor>=1
    # Original units excluded from this minor are the marked union, counted once.
    W=sum(abs(A[i,j]) for i in range(n) for j in range(n) if i in I or j in J)
    rem=A.copy()
    for i in range(n):
        for j in range(n):
            if i in I or j in J:rem[i,j]=0
    left=set(range(n));components=0
    while left:
        a=min(left);seen={a};front=[a]
        while front:
            j=front.pop()
            for k in left:
                if k not in seen and (rem[j,k]!=0 or rem[k,j]!=0):seen.add(k);front.append(k)
        left-=seen;components+=1
    assert W-components+1>=removed
    # Choose optimal tree: first internal unmarked edges, then connect components.
    par=list(range(n))
    def find(x):
        while par[x]!=x:x=par[x]
        return x
    T=zeros(n);marked_tree=0
    for current in [rem,A]:
        for i in range(n):
            for j in range(n):
                if current[i,j]==0 or find(i)==find(j):continue
                par[find(i)]=find(j);T[i,j]=1 if A[i,j]>0 else -1
                marked_tree+=int(i in I or j in J)
    assert sum(abs(x) for x in T)==n-1 and marked_tree==components-1
    E=sum(int(x)**2 for x in A);l1=sum(abs(int(x)) for x in A)
    r=n-g;bound=Fraction(d**r)*Fraction(d+1,d)**(l1-n+1-(W-components+1))
    assert minor<=bound
    R=(A-T).extract(rows,cols)
    wt=[[abs(int(R[i,j])) for j in range(r)] for i in range(r)]
    @lru_cache(None)
    def match(i,used):
        if i==r:return 1
        return d*match(i+1,used)+sum(wt[i][j]*match(i+1,used|(1<<j)) for j in range(r) if wt[i][j] and not (used>>j)&1)
    P=match(0,0)
    rowBound=prod(d+sum(row) for row in wt);colBound=prod(d+sum(wt[i][j] for i in range(r)) for j in range(r))
    assert minor<=P<=min(rowBound,colBound)<=bound
    return g,rho,removed,int(P<min(rowBound,colBound))
count=extra=matching=0
for d in [2,4,8]:
 for n in range(2,8):
  for g0 in range(1,n):
   for trial in range(4):
    if trial%2:
        F=Matrix(n,n-g0,[rng.choice([-2,-1,0,1,2]) for _ in range(n*(n-g0))])
        G=Matrix(n-g0,n,[rng.choice([-2,-1,0,1,2]) for _ in range(n*(n-g0))])
        A=F*G-d*eye(n)
    else:
        C=zeros(n)
        for i in range(g0,n):
            for j in range(n):C[i,j]=rng.choice([-2,-1,0,1,2])
        for j in range(n-1):C[n-1,j]=1
        A=C-d*eye(n)
    if connected(A) and (d*eye(n)+A).rank()<n:
        z=dual_flag(A,d)
        if z:count+=1;extra+=int(z[0]>z[1]);matching+=z[3]
print('dual cofactor flags, exact Smith-independent determinant checks',count,'extra column charges',extra,'strict matching vs row/col product',matching)
# Low-entry mixed q33 witness, with 6 paths of length 17 plus a nilpotent corrected 2x2 block.
d=4;q=33;C0=Matrix([[0,1],[0,0]]);P=4*eye(18)
for i in range(17):P[i,i+1]=1
C=diag(C0,*([P]*6))
for j in range(6):C[0,2+18*j]=1
A=C-d*eye(C.rows)
assert connected(A) and sum(int(x)**2 for x in A)==141
S=smith_normal_form(C,domain=ZZ);vals=[abs(int(S[i,i])) for i in range(C.rows)]
assert vals.count(0)==1 and sum(x%(2**35)==0 for x in vals)==7
assert C[:,0]==zeros(C.rows,1) and C[1,:]==zeros(1,C.cols)
print('q33 connected h/g=7 example: n',C.rows,'E',sum(int(x)**2 for x in A),'rho=0 exact Smith PASS')
# Strict unit and universal signed-count obstruction families.
P=4*eye(19)
for i in range(18):P[i,i+1]=1
for core in [1,4]:
    B=zeros(core) if core==1 else 4*eye(4)-Matrix.ones(4)
    C=diag(B,P);C[0,C.cols-1]=1;A=C-4*eye(C.rows)
    S=smith_normal_form(C,domain=ZZ);vals=[abs(int(S[i,i])) for i in range(C.rows)]
    assert vals.count(0)==1 and sum(x%(2**35)==0 for x in vals)>=2
    print('mixed core size',core,'finite high',sum(x!=0 and x%(2**35)==0 for x in vals),'energy',sum(int(x)**2 for x in A))
print('PASS: exact examples and flags; not unrestricted q33 proof')
