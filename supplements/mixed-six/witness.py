#!/usr/bin/env python3
"""Reconstructed exact direct upper certificates, Python standard library."""
from itertools import product
from fractions import Fraction
from math import prod
W=tuple(product(range(3),repeat=4))
T=tuple(int(k==(i+j)%3 and l==(2*i+j)%3)for i,j,k,l in W)
def matrices(X):
    for a in [1,2,3]:
        b,c=[i for i in [1,2,3]if i!=a];M=[[0]*9 for _ in range(9)]
        for x,v in zip(W,X):M[3*x[0]+x[a]][3*x[b]+x[c]]=v
        yield M
def rank(A):
    M=[list(map(Fraction,r))for r in A];k=0
    for j in range(9):
        i=next((i for i in range(k,9)if M[i][j]),None)
        if i is None:continue
        M[k],M[i]=M[i],M[k]
        for i in range(k+1,9):
            z=M[i][j]/M[k][j];M[i]=[x-z*y for x,y in zip(M[i],M[k])]
        k+=1
        if k==9:break
    return k
def factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            q=1
            while n%p==0:n//=p;q*=p
            yield p,q
        p+=1
    if n>1:yield n,n
def pp_count(A,p,q):
    M=[[x%q for x in row]for row in A];k=0
    def val(x):
        n=0
        while x%p==0:x//=p;n+=1
        return n
    while k<9:
        v=[(val(M[i][j]),i,j)for i in range(k,9)for j in range(k,9)if M[i][j]]
        if not v:break
        e,i,j=min(v);f=p**e;M[k],M[i]=M[i],M[k]
        for row in M:row[k],row[j]=row[j],row[k]
        z=pow(M[k][k]//f,-1,q//f)
        for i in range(k+1,9):
            b=M[i][k]//f*z;M[i]=[(x-b*y)%q for x,y in zip(M[i],M[k])]
            assert M[i][k]==0
        k+=1
    return k
def check(d,Q,slot,a,b,eps):
    sig=1 if d%16==6 else -1;w=d+sig;R={};X={};Y={}
    for x,t in zip(W,T):
        if not t:continue
        X[x]=d;Y[x]=d
        if x[slot] not in (a,b):continue
        y=list(x);y[slot]=a+b-y[slot];y=tuple(y)
        R[x]=sig;R[y]=eps;Y[x]=w;Y[y]=eps if x[slot]==a else eps*w*w
    assert sum(x*x for x in R.values())==12
    A=[X.get(x,0)+R.get(x,0)for x in W];m=d*Q
    good=(d+2*sig)%Q==0
    for H in matrices(A):assert max(pp_count(H,p,q)for p,q in factors(m))==(6 if good else 9)
    if good:
        X=[Y.get(x,0)for x in W]
        assert all((z-d*t-R.get(x,0))%m==0 for x,z,t in zip(W,X,T))
        assert [rank(H)for H in matrices(X)]==[6,6,6]
    return good
yes=no=0
for d in [6,10,22,26,38,42,65542,65546]:
    sig=1 if d%16==6 else -1
    for Q in sorted({8,d+2*sig,16,8*(d+1)}):
        for slot in range(4):
            for a,b in [(0,1),(0,2),(1,2)]:
                for eps in [-1,1]:
                    if check(d,Q,slot,a,b,eps):yes+=1
                    else:no+=1
assert (yes,no)==(336,384)
print(yes,'common integral rank-six cuts, energy12; other',no,'tested residues have generator count9 in each cut')
# Each fixed first-index slice is the local three-way diagonal of weight6.
# Two products mod16, and two mod3 representing the residual.
F16=[[(6,0,0),(1,0,0),(1,0,0)],[(0,1,-2),(0,8,1),(0,1,-2)]]
F3=[[(0,1,0),(0,1,0),(0,2,0)],[(0,1,1),(0,0,1),(0,1,1)]]
def crt(v,z):return (v+16*((z-v)%3)+24)%48-24
G=[[[crt(v,z)for v,z in zip(a,b)]for a,b in zip(f,g)]for f,g in zip(F16,F3)]
R0={(1,1,1):2,(1,2,1):1,(1,2,2):-2,(2,2,1):-2,(2,2,2):-2}
F=[]
for i in range(3):
    for f in G:
        F.append([[int(i==a)for a in range(3)],f[0],
                  [f[1][(k-i)%3]for k in range(3)],
                  [f[2][(l-2*i)%3]for l in range(3)]])
X=[sum(prod(v[x]for v,x in zip(f,w))for f in F)for w in W]
R=[R0.get((j,(k-i)%3,(l-2*i)%3),0)for i,j,k,l in W]
assert len(F)==6 and sum(r*r for r in R)==51
assert all((x-6*t-r)%48==0 for x,t,r in zip(X,T,R))
assert [rank(H)for H in matrices(X)]==[6,6,6]
print('d=6,Q=8: six integer products, energy51, all 81 congruences, all cut ranks6.')
print('Local CRT factors:',G)
