#!/usr/bin/env python3
from itertools import product
from math import gcd
from sympy import Matrix, eye, zeros, diag, ZZ
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

def v2(x):
    x=abs(int(x)); assert x
    return (x & -x).bit_length()-1

def smith(A):
    S=smith_normal_form(A,domain=ZZ)
    return sorted([v2(S[i,i]) for i in range(min(S.shape)) if S[i,i]!=0],reverse=True)

def tail(e,t): return sum(max(x-t,0) for x in e)
# Exact bit-lattice identity from column index, for signed weighted nil Jordan blocks.
count=0
for b,l,x in product(range(1,5),range(1,8),range(-3,4)):
    d=2**b; N=zeros(l)
    for i in range(l-1): N[i,i+1]=x
    C=d*eye(l)+N; e=smith(C)
    for j,r in product(range(l+1),range(b)):
        M=C.row_join(2**r*(N**j)); H=hermite_normal_form(M)
        assert b*l-v2(H.det())==tail(e,b*j+r)
        count+=1
print('bit-lattice Hermite-index checks',count)
# Filter exact witness on full corrected matrices and arbitrary integral couplings in short grid.
count=0
for u,v,w in product(range(-2,3),repeat=3):
    A=diag(0,0,0,8,8); A[0,1]=1; A[0,3]=u; A[1,3]=v; A[2,4]=w
    C=4*eye(5)+A; F=A*(A-8*eye(5)); e=smith(C)
    assert F.rank()==1 and sum(x>=5 for x in e)<=1
    M=C.row_join(F); H=hermite_normal_form(M)
    assert v2(C.det())-v2(H.det())==tail(e,4)
    count+=1
A=diag(0,0,0,8,8); A[0,1]=A[1,3]=1; assert smith(4*eye(5)+A)==[6,2,2,0,0]
print('polynomial-filter integral coupling checks',count)
# Direct exact boundary map profiles for scalar 2-adic C0,C1', arbitrary U.
count=0
for a,r,u in product(range(1,7),range(1,7),range(-4,5)):
    ex=smith(Matrix([[2**a,u],[0,2**r]]));
    def boundary(t):
        mod=2**min(a,t); x=2**max(t-r,0)*u
        return v2(mod//gcd(mod,x))
    for m in range(1,a+r+2):
        assert sum(x>=m for x in ex)==int(a>=m)+int(r>=m)+boundary(m-1)-boundary(m)
        count+=1
print('exact connecting-image adjacent differences',count)
# Weighted low-low matching: exact profile of the integral coupling, no floating point.
count=0; strict=0
for a0,a1,r0,r1 in product(range(1,4),repeat=4):
    m=4
    for u in [(-1,0,0,-1),(1,1,1,1),(0,1,1,0),(2,0,0,2),(1,0,0,0),(0,0,0,0),(1,2,0,1)]:
        U=Matrix(2,2,u); C=diag(2**a0,2**a1,2**r0,2**r1); C[:2,2:]=U
        E=smith(C); high=sum(x>=m for x in E)
        a=[a0,a1]; r=[r0,r1]
        edges=[[int(U[i,j]) % (2**max(0,a[i]+r[j]-m+1))!=0 for j in range(2)] for i in range(2)]
        matching=2 if (edges[0][0] and edges[1][1]) or (edges[0][1] and edges[1][0]) else int(any(x for row in edges for x in row))
        assert high<=matching
        cut=min(sum(x>=t for x in a)+sum(x>=m-t+1 for x in r) for t in range(1,m+1))
        strict+=int(matching<cut); count+=1
print('weighted coupling matching checks',count,'strict structural upper vs marginal cap',strict)
print('PASS: exact integer checks only')
