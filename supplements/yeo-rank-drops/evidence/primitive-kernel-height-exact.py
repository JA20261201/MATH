#!/usr/bin/env python3
"""Exact finite checks supporting (not replacing) the normalized cofactor proof."""
from itertools import combinations
from functools import reduce
from math import gcd, lcm
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

def primitive_coordinates(K, inds):
    if K.cols==0:return {():1}
    vals=[K[list(I),:].det() for I in inds]
    den=lcm(*(int(v.q) for v in vals))
    v=[int(a*den) for a in vals]; common=reduce(gcd,v)
    return dict(zip(inds,[abs(x)//common for x in v]))

def saving(A,I,J):
    n=A.rows
    parent=list(range(n))
    def find(i):
        while parent[i]!=i:
            i=parent[i]
        return i
    W=0; sig=0
    for i in range(n):
        for j in range(n):
            a=abs(int(A[i,j])); sig+=a*(a-1)
            if i in I or j in J: W+=a
            elif a: parent[find(i)]=find(j)
    c=len({find(i) for i in range(n)})
    return sig+W-c+1

def check(C,disjoint=False,q=33):
    n=C.rows; d=4; A=C-d*Matrix.eye(n)
    R=Matrix.hstack(*C.nullspace()) if C.nullspace() else Matrix.zeros(n,0)
    L=Matrix.hstack(*C.T.nullspace()) if C.T.nullspace() else Matrix.zeros(n,0)
    g=R.cols;r=n-g
    if not g:return 0,0,None
    inds=list(combinations(range(n),g))
    LC=primitive_coordinates(L,inds);RC=primitive_coordinates(R,inds)
    S=smith_normal_form(C,domain=ZZ)
    delta=abs(reduce(lambda x,y:x*y,(int(S[i,i]) for i in range(r)),1))
    best=-1; tested=0; normalized=0
    for I,li in LC.items():
        for J,rj in RC.items():
            if not li or not rj:continue
            ii=[i for i in range(n) if i not in I]
            jj=[j for j in range(n) if j not in J]
            v=abs(int(C[ii,jj].det()))
            assert v==delta*li*rj,(C,I,J)
            tested+=1
            normal=saving(A,I,J); best=max(normal,best)
            # exact d=4 condition after normalization, no logarithms:
            # sig+W-c+1+log_{5/4} (li*rj)>=6g
            miss=6*g-normal
            if miss<=0 or li*rj*4**miss>=5**miss:normalized+=1
    if disjoint: assert normalized>0,(C,g,best)
    return tested,normalized,(g,best,max(max(LC.values()),max(RC.values())))

rng=Random(20261225)
total=passcnt=0; count=0
# Arbitrary small low-rank products: no structural claim from enumeration.
for n in range(3,8):
    for t in range(5):
        r=rng.randrange(1,n)
        U=Matrix(n,r,[rng.randrange(-2,3) for _ in range(n*r)])
        V=Matrix(r,n,[rng.randrange(-2,3) for _ in range(n*r)])
        C=U*V
        tested,passed,inf=check(C)
        total+=tested;passcnt+=passed;count+=1
# Connected signed-unit cores with disjoint flat right basis, arbitrary bridges
for t in range(6):
    n=8; A=Matrix.zeros(n)
    for offset in [0,4]:
        for i in range(offset,offset+4):
            for j in range(offset,offset+4):A[i,j]=-1
    for k in range(3):
        i=rng.randrange(4);j,l=rng.sample(range(4,8),2)
        A[i,j]=1;A[i,l]=-1
    # each row's bridge sum must be zero; construct bridges in distinct rows instead.
    for i in range(4):
        if sum(A[i,j] for j in range(4,8))!=0:
            for j in range(4,8):A[i,j]=0
    if all(A[i,j]==0 for i in range(4) for j in range(4,8)):
        A[0,4]=1;A[0,5]=-1
    C=4*Matrix.eye(n)+A
    tested,passed,inf=check(C,True)
    assert inf[0]==2
    print("flat mixed connected",t,inf,tested,passed)
    total+=tested;passcnt+=passed;count+=1
# Primitive nonflat disjoint bases with arbitrary rank-two left interactions.
for t in range(5):
    Z=Matrix([[1,0],[2,0],[0,1],[0,1],[0,2],[0,0]])
    # exact row orthogonal complement of Z
    V=Matrix([[ -2,1,0,0,0,0],[0,0,-1,1,0,0],[0,0,-2,0,1,0],[0,0,0,0,0,1]])
    U=Matrix(6,4,[rng.randrange(-2,3) for _ in range(24)])
    C=U*V
    if C.rank()!=4: continue
    tested,passed,inf=check(C,True)
    total+=tested;passcnt+=passed;count+=1
# Exact high-coordinate connected witness; only check singleton cofactor and SNF.
for L in [2,4,9,18]:
    C=Matrix.zeros(1+2*L)
    for off in [1,1+L]:
        C[0,off]=1
        for j in range(L):
            C[off+j,off+j]=4
            if j+1<L:C[off+j,off+j+1]=1
    S=smith_normal_form(C,domain=ZZ)
    vals=[abs(int(S[i,i])) for i in range(C.rows)]
    assert vals==[1]*(2*L-1)+[4**L,0]
    assert int(C[1:,1:].det())==4**(2*L)
    print("two-path witness",L,"Smith high",4**L,"cofactor",4**(2*L))
print("exact cofactor identities",total,"matrices",count,"pairs passing sufficient normalized 6g screen",passcnt)
