#!/usr/bin/env python3
"""Exact sanity checks for the uniform seven-product construction; no dependencies."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod

if not __debug__:
    raise SystemExit("Verification requires Python without -O/-OO; assertions are disabled.")

def rank(M):
    M=[list(map(F,row)) for row in M]
    e=0
    for c in range(len(M[0])):
        p=next((r for r in range(e,len(M)) if M[r][c]),None)
        if p is None:continue
        M[p],M[e]=M[e],M[p]
        v=M[e][c]
        for r in range(e+1,len(M)):
            if not M[r][c]:continue
            f=M[r][c]/v
            M[r]=[a-f*b for a,b in zip(M[r],M[e])]
        e+=1
        if e==len(M):break
    return e

def mat(D,cols):
    oth=[i for i in range(4) if i not in cols]
    M=[[0]*9 for _ in range(9)]
    for t,v in D.items():
        r=t[cols[0]]*3+t[cols[1]]; c=t[oth[0]]*3+t[oth[1]]
        M[r][c]=v
    return M

def basis(i):return [F(k==i) for k in range(3)]

def run(q):
    Q=2**q
    I=list(product(range(3),repeat=4))
    def T(i,j,k,l):return int((i+j)%3==k and (i+2*j)%3==l)
    def A(i,j,k,l):
        S=[T(t,j,k,l) for t in range(3)]
        return (S[0],S[1]+Q*S[2],S[2]+F(S[1],Q))[i]
    ref={p:A(*p) for p in I}
    def B(i,j,k,l):return int(i==1)*T(2,j,k,l)
    D={p:Q*(v-T(*p)-Q*B(*p)) for p,v in ref.items()}
    assert all(F(v*Q).denominator==1 for v in ref.values())
    assert sum(x*x for x in D.values())==3
    u=[F(0),F(1),F(1,Q)]
    first=[a-b for a,b in zip(basis(0),u)]
    parts=[(F(1),first,basis(j),basis(j),basis((-j)%3)) for j in range(3)]
    t=-F(1,Q+2)
    forms=[(Q+2,[t+F(a==j) for j in range(3)]) for a in range(3)]
    forms.append((-(Q+2)*(t+3*t*t+3*t*t*t),[F(1)]*3))
    for c,h in forms:
        parts.append((c,u,h,[h[(k-2)%3] for k in range(3)],[h[(-l+2)%3] for l in range(3)]))
    assert len(parts)==7
    for idx in I:
        actual=sum(coeff*prod(f[n] for f,n in zip(v,idx)) for coeff,*v in parts)
        assert actual==ref[idx],(q,idx,actual,ref[idx])
    tf={p:T(*p) for p in I}
    dims=lambda vals:tuple(rank(mat(vals,(0,k))) for k in (1,2,3))
    assert dims(tf)==(9,9,9)
    assert dims(ref)==(6,6,6)
    print('q=%d: 81/81 entries; ||QE||^2=3; original/witness flattenings=%s/%s'%(q,dims(tf),dims(ref)))
if __name__=='__main__':
    for q in (1,2,3,4,7,16,60,120):run(q)

