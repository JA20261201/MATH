#!/usr/bin/env python3
"""Exact integer checks of rank-one Smith formula, rank price, projector witnesses and coupling profiles."""
from math import gcd
from functools import reduce
from random import Random
from itertools import product
from sympy import Matrix, eye, zeros, ZZ, diag
from sympy.matrices.normalforms import smith_normal_form, smith_normal_decomp
INF = 10**9
rng=Random(65142)
def v(x):
    x=abs(int(x))
    return (x&-x).bit_length()-1 if x else INF
def smith(C):
    S=smith_normal_form(C,domain=ZZ)
    return [abs(int(S[i,i])) for i in range(min(S.shape))]
def vals(C): return list(map(v,smith(C)))
def high(e,m): return sum(x>=m for x in e)
def norm2(A): return sum(int(x)**2 for x in A)
def primitive(n):
    while True:
        u=[rng.randint(-4,4) for _ in range(n)]
        if reduce(gcd,u)==1:return Matrix(u)
# Exact rank-one Smith identity, including singular corrections.
count=0; singular=0
for n,d,c in product(range(2,7),[2,4,8],range(-4,5)):
    if c==0:continue
    for _ in range(4):
        u,w=primitive(n),primitive(n);A=c*u*w.T;C=d*eye(n)+A
        g=gcd(c,d); tau=int(A.trace());expected=[g]+[d]*(n-2)+[d*abs(d+tau)//g]
        actual=smith(C);assert actual==expected,(A,actual,expected)
        singular+=int(tau==-d);count+=1
print('integer rank-one Smith identities',count,'singular',singular)
# Sharp family for rank=h with q>b, each vector is primitive of squared norm d.
count=0
for b,u in [(1,[1,1]),(2,[1,1,1,1]),(3,[2,1,1,1,1]),(4,[3,2,1,1,1]),(5,[5,2,1,1,1])]:
    # For d=32, 25+4+1+1+1=32.
    d=2**b; u=Matrix(u);assert norm2(u)==d and reduce(gcd,map(int,u))==1
    for q in [b+1,b+3,33]:
        A=(2**(q-b)-1)*u*u.T; C=d*eye(A.rows)+A
        assert A.rank()==1 and norm2(A)==(2**q-d)**2 and high(vals(C),b+q)==1
        A2=diag(A,A,Matrix([[-d]])); C2=d*eye(A2.rows)+A2
        assert A2.rank()==3 and norm2(A2)==d*d+2*(2**q-d)**2 and high(vals(C2),b+q)==3
        count+=2
print('rank=h sharp integer family checks',count)
assert 14**14<32*11**14 and 14*9>121
print('q33 rank-ratio integer comparisons PASS')
# Four simultaneous channels via quaternion norm, reaching minimal n=2H.
from math import isqrt
def four_squares(k):
    sums={}
    for x in range(isqrt(k)+1):
        for y in range(x,isqrt(k)+1):
            if x*x+y*y<=k:sums[x*x+y*y]=(x,y)
    for z,xy in sums.items():
        if k-z in sums:return (*xy,*sums[k-z])
    raise AssertionError(k)
count=0
for b in range(1,9):
    d=2**b;a,b0,c,e=four_squares(d-1)
    X=Matrix([[a,-b0,-c,-e],[b0,a,-e,c],[c,e,a,-b0],[e,-c,b0,a]])
    assert X.T*X==(d-1)*eye(4)
    U=eye(4).col_join(X);assert U.T*U==d*eye(4)
    for q in [b+1,b+3,33]:
        A=(2**(q-b)-1)*U*U.T;C=d*eye(8)+A
        assert A.rank()==4 and norm2(A)==4*(2**q-d)**2 and high(vals(C),b+q)==4
        assert max(vals(C))==b+q
        count+=1
print('sharp four-channel quaternion examples',count)
# Full dimension-law constructions for all H<=8, not a finite proof of optimality.
count=0
for b in range(1,9):
    d=2**b; a,b0,c,e=four_squares(d-1)
    X=Matrix([[a,-b0,-c,-e],[b0,a,-e,c],[c,e,a,-b0],[e,-c,b0,a]])
    U4=eye(4).col_join(X);assert U4.T*U4==d*eye(4)
    for H in range(1,9):
      for q in [b+1,b+3]:
        c0=2**(q-b)-1
        if b==1:
            v0=Matrix([1,1]);A=diag(*([c0*v0*v0.T]*H)); target=2*H
        else:
            l,j=divmod(H,4);blocks=[c0*U4*U4.T]*l
            if j==1:
                V=Matrix([1,1,1,1]) if b==2 else Matrix([1,*four_squares(d-1)])
                blocks.append(c0*V*V.T)
            elif j in [2,3]:
                V=eye(j).col_join(X[:,:j]);assert V.T*V==d*eye(j)
                blocks.append(c0*V*V.T)
            A=diag(*blocks);target=8*l+([0,4,6,7] if b==2 else [0,5,6,7])[j]
        C=d*eye(A.rows)+A
        assert A.rows==target and A.rank()==H and norm2(A)==H*(2**q-d)**2 and high(vals(C),b+q)==H
        count+=1
print('sharp minimal-dimension constructions (b=1..8,H=1..8)',count)


# Fixed two-spectrum symmetric witness vs unit off-diagonal.
for d,lam,mu in [(4,0,8),(8,-4,4),(8,4,-4)]:
 for n in [2,3,4,5]:
    x=d+lam; y=d+mu
    L=2 if n<4 else (4 if n==4 else 8)
    u=Matrix(([1]*L+[0]*n)[:n] if L<=4 else [2,1,1,1,1])
    assert norm2(u)==L
    A=lam*eye(n)+(mu-lam)//L*u*u.T; E=mu**2+(n-1)*lam**2
    assert norm2(A)==E
    expected=2+2-min(2,max(3-(L.bit_length()-1),0))
    assert max(vals(d*eye(n)+A))==expected
    T=diag(*([lam]*(n-1)+[mu]));T[0,n-1]=1
    assert norm2(T)==E+1 and max(vals(d*eye(n)+T))==4
print('fixed-spectrum exact 2/3/4/5 dimension witnesses PASS')
# Rank-one block coupling obstruction with actual Smith bases, including zero factors.
count=0; singular=0; pos=neg=0
for dim0,dim1 in product([1,2,3],repeat=2):
  for _ in range(30):
    C0=Matrix(dim0,dim0,[rng.randint(-5,5) for _ in range(dim0*dim0)])
    C1=Matrix(dim1,dim1,[rng.randint(-5,5) for _ in range(dim1*dim1)])
    if rng.randrange(3)==0:C0[0,:]=zeros(1,dim0)
    if rng.randrange(3)==0:C1[0,:]=zeros(1,dim1)
    D0,S0,T0=smith_normal_decomp(C0,domain=ZZ);D1,S1,T1=smith_normal_decomp(C1,domain=ZZ)
    assert D0==S0*C0*T0 and D1==S1*C1*T1
    aa=[v(D0[i,i]) for i in range(dim0)]; rr=[v(D1[i,i]) for i in range(dim1)]
    x=primitive(dim0);y=primitive(dim1);xp=S0*x;yp=T1.T*y
    xval=list(map(v,xp));yval=list(map(v,yp))
    def al(t):return max([max(0,min(a,t)-z) for a,z in zip(aa,xval)])
    def be(t):return min([t]+[z+max(0,t-r) for r,z in zip(rr,yval)])
    for k in [0,1,-2,4]:
        C=diag(C0,C1);C[:dim0,dim0:]=k*x*y.T
        ex=vals(C);singular+=int(INF in ex)
        def e(t):return max(0,al(t)-be(t)-v(k))
        for m in range(1,9):
            correction=e(m-1)-e(m)
            assert high(ex,m)==high(aa,m)+high(rr,m)+correction
            D=al(m-1)-be(m-1);da=al(m)-al(m-1);db=be(m)-be(m-1)
            assert (correction==1)==(da==0 and db==1 and v(k)<D)
            assert (correction==-1)==(da==1 and db==0 and v(k)<=D)
            count+=1;pos+=int(correction==1);neg+=int(correction==-1)
print('rank-one coupling exact threshold checks',count,'singular presentations',singular,'positive',pos,'negative',neg)
# Actual corrected q33 witnesses: rank-one channel differs by an entry in long row.
J=4*eye(9)
for i in range(8):J[i,i+1]=1
C0=diag(Matrix([[0]]),J);C1=J
for flag,expected in [(0,2),(1,1)]:
    x=zeros(10,1);x[0]=flag;x[9]=1;y=zeros(9,1);y[0]=1
    C=diag(C0,C1);C[:10,10:]=x*y.T
    A=C-4*eye(19)
    assert high(vals(C),35)==expected and norm2(A)==33+flag
    print('q33 singular block witness',flag,'high',expected,'energy',norm2(A))
print('PASS: exact matrix examples, not general q33 proof')
