#!/usr/bin/env python3
"""Exact rational inertia, nullity and square-star regression checks (not proof by enumeration)."""
from sympy import Matrix, eye, zeros
from random import Random
from itertools import combinations
def inertia(M):
    # Symmetric rational congruence elimination; a nonzero off-diagonal with
    # zero diagonals has a 2-dimensional block with one sign of each kind.
    M=Matrix(M); pos=neg=zero=0
    while M.rows:
        n=M.rows
        k=next((i for i in range(n) if M[i,i]),None)
        if k is not None:
            idx=[k]+[i for i in range(n) if i!=k];M=M[idx,idx]
            v=M[0,0];pos+=int(bool(v>0));neg+=int(bool(v<0))
            M=M[1:,1:]-M[1:,0:1]*M[0:1,1:]/v
        else:
            pair=next(((i,j) for i in range(n) for j in range(i+1,n) if M[i,j]),None)
            if pair is None:return pos,neg,zero+n
            i,j=pair;idx=[i,j]+[k for k in range(n) if k!=i and k!=j];M=M[idx,idx]
            M=M[2:,2:]-M[2:,0:2]*M[0:2,0:2].inv()*M[0:2,2:]
            pos+=1;neg+=1
    return pos,neg,zero
def verify(A,d):
    m=A.rows;D=d*d
    assert m==A.cols and all(any(A[i,j] for j in range(m)) for i in range(m))
    assert all(any(A[i,j] for i in range(m)) for j in range(m))
    g=m-(A+d*eye(m)).rank()
    p,n,z=inertia(A.T*A-D*eye(m));s=p+z
    e=sum(int(x)**2 for x in A)
    assert s>=g and 2*(e-m)>=D*g+(D-2)*(s-g),(d,A,g,s,e)
    return e,m,g,s
rng=Random(20261225)
count=0;singular=0
for d in [2,3,4]:
    for m in range(d,7):
        for _ in range(3):
            A=zeros(m)
            for i in range(m):
                for j in rng.sample(range(m),d):A[i,j]=-1
            if any(not any(A[i,j] for i in range(m)) for j in range(m)):continue
            e,n,g,s=verify(A,d);assert g>=1;count+=1;singular+=1
        # generic small active matrices including nonsingular cases
        for _ in range(3):
            A=Matrix(m,m,[rng.randrange(-2,3) for _ in range(m*m)])
            if any(not any(A[i,j] for i in range(m)) for j in range(m)):continue
            if any(not any(A[i,j] for j in range(m)) for i in range(m)):continue
            e,n,g,s=verify(A,d);count+=1;singular+=int(g>0)
    D=d*d
    # Pair of oppositely oriented good stars on common labels.
    A=zeros(D+1)
    for i in range(1,D+1):A[0,i]=A[i,0]=-1
    e,m,g,s=verify(A,d)
    assert (e,m,g,s)==(2*D,D+1,1,2)
    assert 2*(e-m)==D*g+(D-2)*(s-g)
    print('sharp excess example',d,e,m,g,s)
print('exact active square cases',count,'singular',singular)
# K5 circulation matroid example: remove 6 or 5 of ten edges, leave connected.
edges=list(combinations(range(5),2))
def connected(rem):
    reach={0}
    for _ in range(5):
        reach|={u for u,v in rem if v in reach}|{v for u,v in rem if u in reach}
    return len(reach)==5
bases=[I for I in combinations(range(10),6) if connected([e for j,e in enumerate(edges) if j not in I])]
ind5=[I for I in combinations(range(10),5) if connected([e for j,e in enumerate(edges) if j not in I])]
assert len(bases)*2**6==8000 and len(ind5)*2**5==7104
assert all(sum(j in I for I in bases)*2**5==2400 for j in range(10))
print('K5 doubled incidence bases 8000; coordinate count 2400; independent 5-sets 7104')
