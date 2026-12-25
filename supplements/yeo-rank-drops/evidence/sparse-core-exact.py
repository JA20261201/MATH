#!/usr/bin/env python3
"""Exact Smith checks for weighted path compression and new necessary inequalities."""
from itertools import product
from random import Random
from fractions import Fraction as F
from sympy import Matrix, ZZ, eye, zeros, diag
from sympy.matrices.normalforms import smith_normal_form
INF=10**9
rng=Random(67033)
def v2(x):
    x=abs(int(x));return (x&-x).bit_length()-1 if x else INF
def snf(A):
    S=smith_normal_form(A,domain=ZZ)
    return [abs(int(S[i,i])) for i in range(min(S.shape))]
def norm2(A):return sum(int(x)**2 for x in A)
def compress(A,d):
    n=A.rows
    row=[sum(A[i,j]!=0 for j in range(n)) for i in range(n)]
    col=[sum(A[i,j]!=0 for i in range(n)) for j in range(n)]
    P=zeros(n);out={};inc={}
    for i,j in product(range(n),repeat=2):
        if abs(A[i,j])==1 and row[i]==col[j]==1:
            P[i,j]=A[i,j];out[j]=i;inc[i]=j
    B=A-P;e=len(out)
    paths=[];visited=set();cycle_vertices=0
    for v in range(n):
        if v in inc:continue
        p=[v];visited.add(v)
        while p[-1] in out:
            w=out[p[-1]];assert w not in visited;p.append(w);visited.add(w)
        paths.append(p)
    for v in range(n):
        if v in visited:continue
        w=v
        while w not in visited:
            visited.add(w);cycle_vertices+=1;w=out[w]
        assert w==v
    m=len(paths)
    CoreB=Matrix(m,m,lambda i,j:B[paths[i][0],paths[j][-1]])
    D=zeros(m)
    for i,p in enumerate(paths):
        sign=1
        for v,w in zip(p,p[1:]):sign*=-int(P[w,v])
        D[i,i]=sign*d**len(p)
    assert m==n-e and sum(map(len,paths))+cycle_vertices==n
    r=A.rank();s=norm2(A)-r;u=CoreB.rank();EB=norm2(CoreB)
    assert r==e+u and EB==norm2(A)-e==u+s and u<=2*s and EB<=3*s
    active=sum(any(CoreB[i,j]!=0 or CoreB[j,i]!=0 for j in range(m)) for i in range(m))
    assert active<=4*s
    K=D+CoreB
    vals_A=sorted(map(v2,snf(A)));vals_C=sorted(map(v2,snf(d*eye(n)+A)))
    vals_K=sorted([0]*e+list(map(v2,snf(K))))
    assert vals_C==vals_K,(A,K,vals_C,vals_K)
    g=vals_C.count(INF);L=sum(min(v,b) for v in vals_A if v!=INF for b in [d.bit_length()-1]);b=d.bit_length()-1
    Delta=1
    for f in snf(A):
        if f:Delta*=f
    assert Delta**2<=2**s and s>=2*L
    if d==4:
        assert s>=13*g and u<=2*s-12*g
        for q in [1,2,4,8,16,32,33]:
            h=sum(x>=b+q for x in vals_C)
            assert F(q*(h-g))<=2*norm2(A)-F(4401,200)*g-L-2*cycle_vertices
    return g, e,active
count=sing=paths=0
for n,d in product(range(1,8),[2,4,8]):
    for rep in range(30):
        A=Matrix(n,n,[0 if rng.random()<0.72 else rng.choice([-3,-2,-1,1,2,3]) for _ in range(n*n)])
        if rep%5==0:
            # Deliberately singular block, no accidental matrix overwrite.
            A[0,:]=zeros(1,n); A[:,0]=zeros(n,1); A[0,0]=-d
        g,e,active=compress(A,d);count+=1;sing+=int(g>0);paths+=int(e>0)
print('seeded exact compression cases',count,'singular',sing,'with isolated unit entries',paths)
# Long pure paths, signed cycles and coupled singular blocks.
for d,L in [(4,17),(4,16),(4,32),(8,11)]:
    B=zeros(L+1)
    for i in range(L):B[i+1,i]=-1 if i%2 else 1
    A=diag(B,Matrix([[-d]]),Matrix([[0,1],[-1,0]]))
    compress(A,d)
print('large signed paths and singular/cycle cases PASS')
# Numerical rank-deficient illustration.
C=Matrix([[16,8,1],[0,16,2],[0,0,4]]);A=C-4*eye(3)
assert A.rank()==2 and snf(C)==[1,32,32] and norm2(A)==357
assert F(16,9)**2>3
# Rational constants of dimension and singular screens.
assert 2**169*18**72>91**72 and F(19,18)**2>F(10,9)
assert F(69,100)*(F(31,200)+F(9,50))>F(1,40)+F(1,5)
assert F(1,5)**2 < 4*F(69,100)*F(9,50)*(F(69,100)*F(31,200)-F(1,40))
assert F(1,32)/F(69,100)<F(9,50)
assert F(23,20)*13+F(1411,200)==F(4401,200)
assert 33-F(4401,200)<11
print('exact determinant gap example and rational screens PASS')
