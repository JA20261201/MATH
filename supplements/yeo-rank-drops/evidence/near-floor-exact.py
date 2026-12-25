#!/usr/bin/env python3
"""Exact witnesses for nonsingular near-floor and singular equality strata.
Finite checks support, but do not replace, the dimension and energy proofs.
"""
from itertools import product
from math import isqrt
from sympy import Matrix, ZZ, eye, diag, zeros
from sympy.matrices.normalforms import smith_normal_form
INF=10**9
def v2(x):
    x=abs(int(x)); return (x&-x).bit_length()-1 if x else INF
def smith(C):
    S=smith_normal_form(C,domain=ZZ)
    return [abs(int(S[i,i])) for i in range(min(S.shape))]
def high(C,m):
    return sum(v2(x)>=m for x in smith(C))
def norm2(A): return sum(int(x)**2 for x in A)
def four_squares(k):
    sums={}
    for x in range(isqrt(k)+1):
        for y in range(x,isqrt(k)+1):
            if x*x+y*y<=k:sums[x*x+y*y]=(x,y)
    for z,xy in sums.items():
        if k-z in sums:return (*xy,*sums[k-z])
    raise AssertionError(k)
def three_squares(k):
    for x in range(isqrt(k)+1):
        for y in range(isqrt(k-x*x)+1):
            rem=k-x*x-y*y;z=isqrt(rem)
            if z*z==rem:
                u=sorted([x,y,z],key=lambda a:-(a%2));assert [a%2 for a in u]==[1,1,0];return u
    raise AssertionError(k)
def quat(d):
    a,b,c,e=four_squares(d-1)
    X=Matrix([[a,-b,-c,-e],[b,a,-e,c],[c,e,a,-b],[e,-c,b,a]])
    assert X.T*X==(d-1)*eye(4)
    return X
def block(b,q,j):
    d=2**b;c=2**(q-b)-1
    if j==1:
        u=Matrix([1,1] if b==1 else ([1]*4 if b==2 else [1,*four_squares(d-1)]))
        U=u
    else:U=eye(j).col_join(quat(d)[:,:j])
    assert U.T*U==d*eye(j)
    return c*U*U.T
def nonsing_min_dim(b,H):
    l,j=divmod(H,4)
    return 2*H if b==1 else 8*l+([0,4,6,7] if b==2 else [0,5,6,7])[j]
def singular_min_dim(b,a,H):
    if a==0:return nonsing_min_dim(b,H)
    l,j=divmod(H,4)
    return a+2*H if b==1 else a+8*l+([0,3,5,7] if b==2 else [0,4,6,7])[j]
def sum_blocks(blocks):
    return diag(*blocks) if blocks else zeros(0,0)
def nonsing_equality(b,q,H):
    if b==1:return sum_blocks([block(b,q,1)]*H)
    l,j=divmod(H,4);bs=[block(b,q,4)]*l
    if j:bs.append(block(b,q,j))
    return sum_blocks(bs)
nc=0; ec=0
for b,H in product(range(1,9),range(1,9)):
    d=2**b
    for q in [b+1,b+3,33]:
      T=2**q-d;N=nonsing_min_dim(b,H)
      for n in range(2*H,N+2):
        if n>=N:A0=nonsing_equality(b,q,H);gap=0
        else:
            l,j=divmod(H,4);assert j
            A0=sum_blocks([block(b,q,4)]*l+[Matrix([[T,1],[0,0]])]*j);gap=j
        A=diag(A0,zeros(n-A0.rows));C=d*eye(n)+A
        assert A.shape==(n,n) and A.rank()==H and high(C,b+q)==H and C.det()!=0
        assert A*A==T*A and norm2(A)==H*T*T+gap
        assert norm2(A-A.T)==2*gap
        nc+=1;ec+=int(gap>0)
print('nonsingular exact near-floor constructions',nc,'deficient-dimension witnesses',ec)
# Singular glued residue blocks; note the kernel vector is primitive.
def singular_glue(b,q,j):
    d=2**b;T=2**q-d
    if b==2 and j==1:
        k=Matrix([1,1,0,0]);U=Matrix([1,-1,1,1])
    elif b==2 and j==2:
        k=Matrix([0,0,1,-1,0,0]);U=Matrix([[1,1],[1,-1],[1,0],[1,0],[0,1],[0,1]])
    elif b>=3 and j==1:
        y,z,t=three_squares(d-2);k=Matrix([1,-1,0,0,0]);U=Matrix([1,1,y,z,t])
    else:raise AssertionError((b,j))
    assert k.T*k==Matrix([[2]]) and U.T*U==d*eye(j) and k.T*U==zeros(1,j)
    A=-(d//2)*k*k.T+(T//d)*U*U.T
    C=d*eye(A.rows)+A
    assert C*k==zeros(A.rows,1) and C*U==2**q*U
    return A
sc=0;gc=0
for b,a,H in product(range(1,9),[1,2,3],range(1,9)):
    d=2**b
    for q in [b+1,b+3]:
        T=2**q-d;l,j=divmod(H,4)
        glued=b>=2 and (j==1 or (b==2 and j==2))
        if glued:
            A=diag(zeros(a-1)-d*eye(a-1),nonsing_equality(b,q,4*l),singular_glue(b,q,j))
        else:
            A=diag(-d*eye(a),nonsing_equality(b,q,H))
        n=singular_min_dim(b,a,H)
        assert A.shape==(n,n) and A==A.T and A.rank()==a+H
        C=d*eye(n)+A;S=smith(C)
        assert sum(x==0 for x in S)==a and high(C,b+q)==a+H
        assert norm2(A)==a*d*d+H*T*T
        tor=1
        for x in S:
            if x:tor*=x
        assert tor*(2 if glued else 1)==(2**q)**H*d**(n-a-H)
        sc+=1;gc+=int(glued)
print('singular minimum-dimension equality constructions',sc,'glued',gc)
# Small singular SNF illustrations in the text.
for b,j in [(2,1),(2,2),(3,1),(4,1),(8,1)]:
    A=singular_glue(b,b+1,j);print('glued Smith',b,j,smith(2**b*eye(A.rows)+A))
print('PASS: exact integer witnesses; no claim of global q33 solution')
