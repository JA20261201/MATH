#!/usr/bin/env python3
"""Finite replay of dense polynomial frames at the divisible boundary.

Independent random invertible frames, actual truncated free-word
multiplication, and direct polynomial constraint ranks on all requested
sample subsets. No third-party dependencies. Not an unbounded proof.
"""
import argparse
from itertools import combinations, product
from random import Random


def check(ok,message):
    if not ok:
        raise ValueError(message)


def rref(rows,n,p):
    rows=[list(v) for v in rows]
    r=0;piv=[]
    for j in range(n):
        i=next((i for i in range(r,len(rows)) if rows[i][j]%p),None)
        if i is None:
            continue
        rows[r],rows[i]=rows[i],rows[r]
        c=pow(rows[r][j]%p,-1,p)
        rows[r]=[v*c%p for v in rows[r]]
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


def inverse(M,p):
    n=len(M)
    aug=[tuple(row)+tuple(int(i==j) for j in range(n)) for i,row in enumerate(M)]
    R,piv=rref(aug,n,p)
    if len(piv)!=n:
        return None
    check(all(R[i][j]==int(i==j) for i in range(n) for j in range(n)),
          "inverse elimination failed")
    return tuple(tuple(row[n:]) for row in R)


def matvec(M,y,p):
    return tuple(sum(x*v for x,v in zip(row,y))%p for row in M)


def ueval(G,b,q,t,p):
    return tuple(tuple(sum(row[d*b+i]*pow(t,d,p) for d in range(q))%p
                       for i in range(b)) for row in G)


def frame(b,q,x,p,rng,corrupt=False):
    n=b*q
    for attempt in range(1000):
        y=tuple(tuple(rng.randrange(p) for _ in range(b)) for h in x)
        M=tuple(tuple(pow(t,d,p)*v[i]%p for t,v in zip(x,y))
                for d in range(q) for i in range(b))
        G=inverse(M,p)
        if G is not None:
            break
    else:
        raise ValueError("failed to generate an invertible frame")
    if corrupt:
        G=(((G[0][0]+1)%p,)+G[0][1:],)+G[1:]
    # Check directly at every target; no inverse identity is assumed
    # in the output contraction.
    for h,t in enumerate(x):
        U=ueval(G,b,q,t,p)
        check(matvec(U,y[h],p)==tuple(int(i==h) for i in range(n)),
              "frame target identity failed")
    return y,M,G


def lagrange(nodes,z,p):
    ans=[]
    for i,t in enumerate(nodes):
        num=den=1
        for j,v in enumerate(nodes):
            if j!=i:
                num=num*(z-v)%p;den=den*(t-v)%p
        ans.append(num*pow(den,-1,p)%p)
    return tuple(ans)


def mul(x,y,r,p):
    ans={}
    for s,c in x.items():
        for t,d in y.items():
            w=s+t
            if len(w)<=r:
                v=(ans.get(w,0)+c*d)%p
                if v:
                    ans[w]=v
                else:
                    ans.pop(w,None)
    return ans


def subset_module_checks(M,G,b,q,t,p):
    n=b*q
    # Unknown f(z) has q coefficient vectors in F_p^n. For each
    # sample, column-space membership in U(t) is equivalent to the
    # transformed block identities (Mf)_d=t^d (Mf)_0.
    rows={}
    mixed=0
    for z in t:
        U=ueval(G,b,q,z,p)
        cols=tuple(tuple(U[h][i] for h in range(n)) for i in range(b))
        check(rank(cols,n,p)==b,"sample frame lost rank")
        for i,col in enumerate(cols):
            check(matvec(M,col,p)==tuple(pow(z,d,p)*int(j==i)%p
                                         for d in range(q) for j in range(b)),
                  "sample transformation disagrees with actual column space")
        axes=sum(rank(cols+(tuple(int(i==h) for i in range(n)),),n,p)==b for h in range(n))
        mixed+=axes<b
        R=[]
        for d in range(1,q):
            for i in range(b):
                form=tuple((M[d*b+i][h]-pow(z,d,p)*M[i][h])%p for h in range(n))
                R.append(tuple(pow(z,k,p)*v%p for k in range(q) for v in form))
        rows[z]=R
    # Explicit b polynomial vector solutions U(z)e_i, verify
    # linear independence and every constraint directly.
    sols=tuple(tuple(G[h][d*b+i] for d in range(q) for h in range(n)) for i in range(b))
    check(rank(sols,n*q,p)==b,"frame's polynomial columns dependent")
    checks=0
    for v in sols:
        check(all(sum(a*c for a,c in zip(R,v))%p==0 for z in t for R in rows[z]),
              "frame polynomial does not satisfy sample constraints")
    for size in (2*q-1,2*q):
        for sub in combinations(t,size):
            A=[R for z in sub for R in rows[z]]
            check(n*q-rank(A,n*q,p)==b,"sample subset fails to recover polynomial frame")
            checks+=1
    return checks,mixed


def verify(a,b,q,p,rng):
    n=b*q;r=a*b;k=a+r;K=a*(n-1)+1;m=K+r*(q-1)
    x=tuple(range(n));t=tuple(range(n,n+m))
    check(n+m<=p and all(p%d for d in range(2,int(p**0.5)+1)),
          "field too small or not prime")
    frames=tuple(frame(b,q,x,p,rng) for _ in range(r))
    if r>1:
        check(len({G for y,M,G in frames})>1,"all frames coincident")
    checks=tuple(subset_module_checks(M,G,b,q,t,p) for y,M,G in frames)
    subsets=sum(x for x,y in checks)
    mixed=sum(y for x,y in checks)
    # Build actual algebra input maps. At each radical slot j and
    # sample t, basis e_h has letter i coefficient U_j(t)[h,i].
    sample_maps=[]
    for z in t:
        scalar=tuple({():v} if v else {} for v in lagrange(x,z,p))
        slots=[scalar]*a
        for y,M,G in frames:
            U=ueval(G,b,q,z,p)
            slots.append(tuple({(i,):v for i,v in enumerate(row) if v}
                               for row in U))
        sample_maps.append(slots)
    # Build every output readout as a word-specific linear functional.
    # The coefficient of a word is product of target y-coordinates,
    # multiplied by the ordinary interpolation weight of the sample.
    words=tuple(product(range(b),repeat=r))
    readwords=[]
    for h in range(n):
        readwords.append({word:prodmod((frames[j][0][h][i] for j,i in enumerate(word)),p)
                          for word in words})
    read=tuple(lagrange(t,z,p) for z in x)
    tuples=outputs=0
    # Cache the radical products only. This is independent of
    # interpolation and exact for every full basis tuple because the
    # first a input factors are scalars. Multiplication still uses the
    # explicit sparse ordered word algebra.
    for radseq in product(range(n),repeat=r):
        radproducts=[]
        for slots in sample_maps:
            pol={():1}
            for j,h in enumerate(radseq):
                pol=mul(pol,slots[a+j][h],r,p)
            radproducts.append(pol)
        contracted=tuple(tuple(sum(c*R.get(w,0) for w,c in pol.items())%p
                               for R in readwords) for pol in radproducts)
        for scseq in product(range(n),repeat=a):
            scales=tuple(prodmod((slots[j][h].get((),0) for j,h in enumerate(scseq)),p)
                         for slots in sample_maps)
            seq=scseq+radseq
            for h,w in enumerate(read):
                got=sum(w[c]*scales[c]*contracted[c][h] for c in range(m))%p
                check(got==int(all(i==h for i in seq)),
                      f"frame diagonal failed at {seq}, label {h}")
                outputs+=1
            tuples+=1
    return tuples,outputs,subsets,r,mixed


def prodmod(xs,p):
    out=1
    for x in xs:
        out=out*x%p
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    rng=Random(304)
    try:
        if args.negative_fixture:
            frame(2,2,(0,1,2,3),17,rng,True)
            raise ValueError("negative fixture unexpectedly passed")
        cases=((1,2,2,17),(2,2,2,17),(1,3,2,17),(1,2,3,17),(1,3,1,7))
        tuples=outputs=subsets=frames=mixed=0
        for a,b,q,p in cases:
            u,v,s,f,w=verify(a,b,q,p,rng)
            tuples+=u;outputs+=v;subsets+=s;frames+=f;mixed+=w
        check(mixed>0,"no dense noncoordinate sample spaces")
        print(f"Prime-field constructions {len(cases)}; independent dense frames {frames}; noncoordinate sample spaces {mixed}")
        print(f"Actual truncated-word diagonal: basis tuples {tuples}; output identities {outputs}")
        print(f"Direct constrained polynomial ranks on all (2q-1)- and 2q-subsets: {subsets}")
        print("PASS: finite frame/interpolation checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
