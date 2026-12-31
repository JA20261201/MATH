#!/usr/bin/env python3
"""Exact, small, stdlib-only diagnostics for Zero-Diagonal-Face.md.
This is not an exhaustive proof about arbitrary lifts. Run python3 -IB ..."""
from itertools import product, permutations
from collections import Counter
from random import Random
from math import gcd, factorial, prod

N=range(3); W=list(product(N,repeat=3))
def ix(i,j,k):return 9*i+3*j+k

def sparse(b,c):
    h=[0]*27
    for i in N:
        h[ix(i,(i+1)%3,(i+2)%3)]=b[i]
        h[ix(i,(i+2)%3,(i+1)%3)]=c[i]
    return h

def koszul(h):
    m=[[0]*9 for _ in range(9)]
    for i,j,k in W:
        for u in N:
            if i==u: continue
            t=3-i-u
            eps=1 if (u-i)%3==1 else -1
            m[3*t+k][3*u+j]+=eps*h[ix(i,j,k)]
    return m

def checked_blocks(b,c):
    k=koszul(sparse(b,c))
    actual={(i,j):k[i][j] for i,j in product(range(9),repeat=2) if k[i][j]}
    exp={(1,3):-b[2],(2,6):c[1],(3,1):c[2],(5,7):-b[0],(6,2):-b[1],(7,5):c[0],
         (0,4):-c[2],(0,8):b[1],(4,0):b[2],(4,8):-c[0],(8,0):-c[1],(8,4):b[0]}
    assert actual=={key:v for key,v in exp.items() if v}
    ids=(0,4,8); m=[[k[i][j] for j in ids] for i in ids]
    assert det3(m)==prod(b)-prod(c)
    assert m[0][0]*m[1][1]-m[0][1]*m[1][0]==b[2]*c[2]
    return k

def rational_rank(a):
    a=[r[:] for r in a]; k=0
    for j in range(len(a[0])):
        z=next((i for i in range(k,len(a)) if a[i][j]),None)
        if z is None:continue
        a[z],a[k]=a[k],a[z]
        for i in range(k+1,len(a)):
            if a[i][j]:
                e,f=a[k][j],a[i][j]
                row=[x*e-y*f for x,y in zip(a[i],a[k])]
                g=0
                for v in row:g=gcd(g,v)
                a[i]=[v//g for v in row] if g else row
        k+=1
        if k==len(a):break
    return k

def local_nonzero_rank(a,p,q):
    a=[[v%q for v in r] for r in a]; k=0
    def content(x):
        if x==0:return q
        t=1
        while x%(p*t)==0:t*=p
        return t
    while k<len(a):
        val,i,j=min((content(a[i][j]),i,j) for i in range(k,len(a)) for j in range(k,len(a[0])))
        if val==q:break
        a[i],a[k]=a[k],a[i]
        for row in a:row[k],row[j]=row[j],row[k]
        rr=[u*pow(a[k][k]//val,-1,q)%q for u in a[k]]
        assert rr[k]==val
        for i in range(k+1,len(a)):
            assert a[i][k]%val==0
            r=a[i][k]//val
            if r:a[i]=[(x-r*y)%q for x,y in zip(a[i],rr)]
            assert not a[i][k]
        k+=1
    return k

def det3(M):
    a,b,c=M[0];d,e,f=M[1];g,h,i=M[2]
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def char(M,Nm):
    # coefficients ascending in x of det(N-xM), exact integer interpolation
    # with direct polynomial products rather than division/eigenvalues.
    v=[0,0,0,0]
    for pp in permutations(range(3)):
        s=1 if sum(pp[i]>pp[j] for i in range(3) for j in range(i+1,3))%2==0 else -1
        pol=[1]
        for i,j in enumerate(pp):
            nxt=[0]*(1+len(pol))
            for k,a in enumerate(pol):
                nxt[k]+=a*Nm[i][j];nxt[k+1]-=a*M[i][j]
            pol=nxt
        for k,a in enumerate(pol):v[k]+=s*a
    return v

def disc(coeff):
    d,c,b,a=coeff
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def perturb(h,q,t):
    A=[[h[ix(1,j,k)]+q*t*(j==k) for k in N] for j in N]
    B=[[h[ix(2,j,k)]+q*t*(j+1)*(j==k) for k in N] for j in N]
    d=det3(A); pol=char(A,B)
    assert pol[-1]==-d
    return A,B,d*disc(pol)

def four_sign():
    for i,j,k in W:
        weight=0
        for s,t in product((-1,1),repeat=2):
            e=(1,s,t);weight+=s*t*e[i]*e[j]*e[k]
        assert weight==4*(len({i,j,k})==3)

def upper(b,c,q,n):
    h=sparse(b,c); got=[0]*27
    if b[0]%q and c[0]%q:
        r1=b[1]*pow(c[1],-1,q)%q;r2=b[2]*pow(c[2],-1,q)%q
        v=[1,pow(r2,-1,q),r1]
        u=[b[i]*pow(v[(i+1)%3],-1,q)%q for i in N]
        got=[u[i]*v[j] if len({i,j,k})==3 else 0 for i,j,k in W]
        if n==5:got[ix(0,2,1)]+=c[0]-u[0]*v[2]
    else:
        assert n==3+int(bool(b[0]%q or c[0]%q))
        if b[0]%q:got[ix(0,1,2)]=b[0]
        if c[0]%q:got[ix(0,2,1)]=c[0]
        for t in range(1,17):
            A,B,P=perturb(h,q,t)
            if P:break
        else:raise AssertionError("no regular pencil at 16 consecutive t")
        for j,k in product(N,repeat=2):
            got[ix(1,j,k)]=A[j][k];got[ix(2,j,k)]=B[j][k]
    assert all((x-y)%q==0 for x,y in zip(got,h))

def check():
    four_sign();rng=Random(38573521);counts=Counter();detmiss=0
    for p,q in [(2,2),(3,3),(2,4),(5,5),(2,8),(3,9),(5,25)]:
        units=[a for a in range(1,q) if a%p]
        vals=range(q) if q<10 else (0,1,5,10,15,20,24)
        for b0,c0 in product(vals,repeat=2):
            b=[b0,rng.choice(units),rng.choice(units)];c=[c0,rng.choice(units),rng.choice(units)]
            h=sparse(b,c);k=checked_blocks(b,c)
            e=sum(x%q!=0 for x in (b0,c0,prod(b)-prod(c)))
            assert e in (0,2,3)
            n=(6+e+1)//2
            counts[n]+=1
            assert local_nonzero_rank(k,p,q)==6+e
            hx=[v+q*rng.randrange(-3,4) for v in h]
            assert rational_rank(koszul(hx))>=6+e
            if n==5 and prod(b)*prod(c)*(prod(b)-prod(c))%q==0:detmiss+=1
            upper(b,c,q,n)
    # Verify the leading coefficient via fifteenth differences on independent
    # literal slice pairs (the proof gives uniform existence, tests are finite).
    for q in (2,3,8):
        h=sparse((0,5,-11),(0,1,7))
        ds=[perturb(h,q,t)[2] for t in range(16)]
        for _ in range(15):ds=[v-u for u,v in zip(ds,ds[1:])]
        assert ds==[factorial(15)*4*q**15]
    k=checked_blocks([2,1,1],[6,1,1]);assert local_nonzero_rank(k,2,8)==9
    assert 2*6*(2-6)%8==0
    print("Koszul position/sign table, four-term polarization and integer q-lift constructions pass")
    print("3/4/5 cases:",dict(sorted(counts.items())),"; rank-5 cases missed by scalar determinant mod q:",detmiss)
    print("15th finite differences = 15!*4*q^15 for q=2,3,8; literal Q=8 has 9 active local pivots")
    print("finite diagnostics, not exhaustive proof of all lifts")
if __name__=='__main__':check()
