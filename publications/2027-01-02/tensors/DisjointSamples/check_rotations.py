#!/usr/bin/env python3
"""Finite replay of rotating partitions and interpolation sample counts.

All chosen small examples are tested on every basis input tuple by
actual ordered truncated multiplication over prime fields. A broader
integer grid checks degree, balanced lengths, and capacity arithmetic.
This is bounded evidence, not the unbounded theorem.
"""
import argparse
from itertools import product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def ceildiv(x,y):
    return (x+y-1)//y


def parameters(a,b,n):
    q,c=divmod(n,b)
    r=a*b
    K=a*(n-1)+1
    B=K+a*(n-b)
    m=B+ceildiv(a*c*(b-c),n)
    return q,c,r,K,B,m


def partitions(a,b,n,static=False):
    q,c,r,K,B,m=parameters(a,b,n)
    big=c*(q+1)
    groups=[]
    sizes=(q+1,)*c+(q,)*(b-c)
    counts=[0]*n
    for j in range(r):
        offset=0 if static else j*big%n
        labels=tuple((offset+i)%n for i in range(n))
        row=[]
        at=0
        for L in sizes:
            row.append(labels[at:at+L])
            at+=L
        check(at==n and len({h for H in row for h in H})==n,
              "partition not a cover")
        for h in labels[:big]:
            counts[h]+=1
        groups.append(tuple(row))
    budget=ceildiv(r*big,n)
    check(max(counts)<=budget,"rotation exceeds big-group quota")
    check(max(counts)-min(counts)<=1,"rotation not balanced")
    # Group indices per radical slot and actual degree for every target.
    words=tuple(tuple(next(i for i,H in enumerate(row) if h in H) for row in groups)
                for h in range(n))
    degrees=tuple(K-1+sum(len(row[i])-1 for i,row in zip(word,groups))
                  for word in words)
    check(max(degrees)==m-1,"degree budget not attained exactly")
    check(all(degree<=m-1 for degree in degrees),"insufficient sample count")
    return groups,words,degrees,counts


def lagrange(nodes,z,p):
    ans=[]
    for i,t in enumerate(nodes):
        num=den=1
        for j,v in enumerate(nodes):
            if i!=j:
                num=num*(z-v)%p
                den=den*(t-v)%p
        ans.append(num*pow(den,-1,p)%p)
    return tuple(ans)


def mul(x,y,r,p):
    """Sparse ordered noncommutative product, truncated beyond r."""
    out={}
    for u,a in x.items():
        for v,b in y.items():
            w=u+v
            if len(w)<=r:
                val=(out.get(w,0)+a*b)%p
                if val:
                    out[w]=val
                else:
                    out.pop(w,None)
    return out


def diagonal(a,b,n,p):
    q,c,r,K,B,m=parameters(a,b,n)
    groups,words,degrees,counts=partitions(a,b,n)
    x=tuple(range(n))
    t=tuple(range(n,n+m))
    check(n+m<=p and all(p%i for i in range(2,int(p**0.5)+1)),
          "finite prime field too small")
    check(not set(x)&set(t),"overlapping interpolation nodes")
    # At each sample, actual algebra input map on basis vectors:
    # first a scalar slots, remaining r slots independently partitioned.
    factors=[]
    for z in t:
        scalar=tuple({():v} if v else {} for v in lagrange(x,z,p))
        slots=[scalar]*a
        for row in groups:
            entries=[{} for _ in range(n)]
            for i,H in enumerate(row):
                for h,v in zip(H,lagrange(tuple(x[h] for h in H),z,p)):
                    if v:
                        entries[h][(i,)]=v
            slots.append(tuple(entries))
        factors.append(slots)
    read=tuple(lagrange(t,z,p) for z in x)
    tuples=identities=0
    for seq in product(range(n),repeat=a+r):
        sample=[]
        for slots in factors:
            value={():1}
            for j,h in enumerate(seq):
                value=mul(value,slots[j][h],r,p)
            sample.append(value)
        for h,word in enumerate(words):
            result=sum(row.get(word,0)*coef for row,coef in zip(sample,read[h]))%p
            check(result==int(all(i==h for i in seq)),
                  f"rotating-word diagonal failed at {seq}, output {h}")
            identities+=1
        tuples+=1
    return tuples,identities,m,K+r*(ceildiv(n,b)-1)


def arithmetic():
    cases=improved=nondivisible=threshold=unequal=0
    for a in range(1,8):
        for b in range(1,9):
            for n in range(b,41):
                q,c,r,K,B,m=parameters(a,b,n)
                _,_,degrees,counts=partitions(a,b,n)
                static=K+r*(ceildiv(n,b)-1)
                check(m<=static,"rotating bound worse than static")
                improved+=m<static
                nondivisible+=c!=0
                # Explicit balanced integer lengths with total m.
                L,R=divmod(m,r)
                lengths=(L,)*(r-R)+(L+1,)*R
                check(sum(lengths)==m and max(lengths)-min(lengths)<=1,
                      "invalid balanced lengths")
                # Compare floor((L+1)^2/4) with its independent
                # maximizing product characterization.
                terms=tuple(max(u*(ell+1-u) for u in range(ell+2)) for ell in lengths)
                check(all(z==(ell+1)**2//4 for z,ell in zip(terms,lengths)),
                      "integer product maximum mismatch")
                check(n*K<=b*sum(terms),"sample count violates lower feasibility")
                if n>=a*c*(b-c):
                    check(m==B+int(c>0),"threshold case did not attain B+[c>0]")
                    threshold+=1
                unequal+=len(set(counts))>1
                cases+=1
    check(improved>0 and nondivisible>0 and unequal>0,"missing arithmetic regime")
    return cases,improved,nondivisible,threshold,unequal


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            # Holding the same big group fixed instead of rotating
            # overloads its labels in this genuinely improved case.
            partitions(1,3,4,static=True)
            raise ValueError("negative fixture unexpectedly passed")
        cases=((1,1,2,7),(2,1,2,11),(3,1,2,11),(1,2,2,7),
               (1,2,3,11),(1,2,5,17),(2,2,3,17),(1,3,4,17),
               (1,4,5,17),(1,3,3,7),(1,1,1,3))
        total=values=small_improved=0
        for a,b,n,p in cases:
            q,v,m,static=diagonal(a,b,n,p)
            total+=q;values+=v;small_improved+=m<static
        n,i,c,t,u=arithmetic()
        print(f"Prime-field constructions: {len(cases)}; basis tuples {total}; output identities {values}; strictly improved cases {small_improved}")
        print(f"Arithmetic cases (a<=7,b<=8,b<=n<=40): {n}; strict improvements {i}; nondivisible {c}")
        print(f"Threshold identity cases {t}; unequal big-group counts {u}; all balanced-length lower feasibility checks passed")
        print("PASS: finite rotation/interpolation checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
