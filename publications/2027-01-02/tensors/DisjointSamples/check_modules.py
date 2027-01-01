#!/usr/bin/env python3
"""Finite exact constrained polynomial-module checks over F5/F7.

Reduced-basis degree multiplicities are recovered from Hilbert-function
differences, not by assuming the lower bound. Target costs are solved
independently as finite affine linear systems. Includes all ordered
pairs of rank<=1 subspaces of F5^3 and seeded larger cases.
"""
import argparse
from itertools import product
from random import Random


def check(ok,message):
    if not ok:
        raise ValueError(message)


def rref(rows,n,p):
    rows=[list(v) for v in rows]
    piv=[]
    r=0
    for j in range(n):
        i=next((i for i in range(r,len(rows)) if rows[i][j]%p),None)
        if i is None:
            continue
        rows[r],rows[i]=rows[i],rows[r]
        inv=pow(rows[r][j]%p,-1,p)
        rows[r]=[v*inv%p for v in rows[r]]
        for i,row in enumerate(rows):
            if i!=r and row[j]:
                c=row[j]
                rows[i]=[(x-c*y)%p for x,y in zip(row,rows[r])]
        piv.append(j);r+=1
        if r==len(rows):
            break
    return rows[:r],piv


def rank(rows,n,p):
    return len(rref(rows,n,p)[1])


def nullspace(rows,n,p):
    R,piv=rref(rows,n,p)
    ans=[]
    for j in range(n):
        if j in piv:
            continue
        u=[0]*n;u[j]=1
        for i,k in enumerate(piv):
            u[k]=-R[i][j]%p
        ans.append(tuple(u))
    return ans


def module_check(p,n,b,samples,targets,spaces):
    L=len(samples)
    check(len(set(samples+targets))==L+n,"sample/target nodes not disjoint")
    check(all(rank(U,n,p)<=b for U in spaces),"sample rank constraint violated")
    orth=[nullspace(U,n,p) for U in spaces]
    costs=[None]*n
    degrees=[];prev=last=0
    for d in range(L+1):
        nv=n*(d+1)
        A=[tuple(u[i]*pow(t,k,p)%p for k in range(d+1) for i in range(n))
           for t,space in zip(samples,orth) for u in space]
        dim=nv-rank(A,nv,p)
        diff=dim-prev
        check(last<=diff<=n,"invalid polynomial-module Hilbert differences")
        degrees.extend([d]*(diff-last))
        prev=dim;last=diff
        for h,x in enumerate(targets):
            if costs[h] is not None:
                continue
            X=[tuple(int(i==j)*pow(x,k,p)%p for k in range(d+1) for i in range(n))
               for j in range(n)]
            M=A+X
            y=[0]*len(A)+[int(j==h) for j in range(n)]
            if rank(M,nv,p)==rank([v+(z,) for v,z in zip(M,y)],nv+1,p):
                costs[h]=d
    check(len(degrees)==n and all(w is not None for w in costs),"incomplete module/cost recovery")
    # Degree multiplicity count and sum formula from direct Hilbert dimensions.
    check(sum(degrees)==sum(n-rank(U,n,p) for U in spaces),"degree sum disagrees with actual codimension")
    for t in range(L):
        found=sum(w<=t for w in costs)
        cap=sum(d+1 for d in degrees[:b] if d<=t)
        check(found<=cap,"low-degree target count exceeds b-degree bound")
    deficit=sum(max(0,L-w) for w in costs)
    bound=b*((L+1)**2//4)
    check(deficit<=bound,"module deficit bound failed")
    return costs,degrees,deficit,bound


def lines(p,n):
    ans=[]
    for u in product(range(p),repeat=n):
        i=next((i for i,x in enumerate(u) if x),None)
        if i is not None and u[i]==1:
            ans.append((u,))
    return ((),)+tuple(ans)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        p=5;n=3;b=1
        if args.negative_fixture:
            module_check(p,n,b,(0,1),(2,3,4),(((1,0,0),(0,1,0)),()))
            raise ValueError("negative fixture unexpectedly passed")
        spaces=(((1,1,0),),((0,0,1),))
        cost,degree,_,_=module_check(p,n,b,(0,1),(2,3,4),spaces)
        check(cost==[2,2,1] and sum(cost)*b<n*(n-b),"raw weight counterexample failed")
        cases=tests=equal=drop=mixed=schedules=0

        def test(p,n,b,L,spaces):
            nonlocal cases,tests,equal,drop,mixed
            _,_,deficit,bound=module_check(p,n,b,tuple(range(L)),tuple(range(L,L+n)),spaces)
            cases+=1;tests+=L;equal+=deficit==bound
            for U in spaces:
                d=rank(U,n,p)
                drop+=d<b
                axes=sum(rank(tuple(U)+(tuple(int(i==h) for i in range(n)),),n,p)==d
                         for h in range(n))
                mixed+=axes<d
            return deficit,bound

        all_lines=lines(5,3)
        for U,V in product(all_lines,repeat=2):
            test(5,3,1,2,(U,V))
        rng=Random(303)
        for p,n,b,L,r in ((5,3,2,2,2),(7,3,1,4,3),(7,4,2,3,2),
                          (7,3,2,4,3),(7,4,1,3,3)):
            for _ in range(16):
                ds=bs=0
                for j in range(r):
                    spaces=tuple(tuple(tuple(rng.randrange(p) for _ in range(n))
                                       for _ in range(rng.randrange(b+1)))
                                 for _ in range(L))
                    d,z=test(p,n,b,L,spaces);ds+=d;bs+=z
                check(ds<=bs,"multi-slot deficit failed")
                schedules+=1
        check(drop and mixed and equal,"missing rank drops, mixed spaces, or equality")
        print(f"Raw weight counterexample: w={cost}, d={degree}; total {sum(cost)} < 6")
        print(f"Exact polynomial modules {cases}; low-degree inequalities {tests}; sharp deficit cases {equal}")
        print(f"Rank-drop sample spaces {drop}; noncoordinate sample spaces {mixed}; multi-slot schedules {schedules}")
        print("PASS: finite module/deficit checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
