#!/usr/bin/env python3
"""Finite adaptive-padding replay (C306).

RREF/constraint approach follows the companion check_obstructions.py,
but this program recovers Hilbert degree multiplicities and checks
the new exact loss decomposition, all subset-span/rank/essential
bounds, and explicit maximum-span padding. This is not an unbounded
proof or tensor-level formalization.
"""
import argparse
from itertools import combinations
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
        rows[r]=[x*c%p for x in rows[r]]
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
    out=[]
    for j in range(n):
        if j not in piv:
            v=[0]*n;v[j]=1
            for i,k in enumerate(piv):
                v[k]=-R[i][j]%p
            out.append(tuple(v))
    return out


def axis(n,h):
    return tuple(int(i==h) for i in range(n))


def evaluate_coeffs(v,x,n,d,p):
    # Horner on each coordinate of a degree-bounded polynomial vector.
    out=[0]*n
    for k in range(d,-1,-1):
        out=[(z*x+y)%p for z,y in zip(out,v[k*n:(k+1)*n])]
    return tuple(out)


def module_data(samples,targets,spaces,n,b,p):
    L=len(samples)
    check(len(set(samples+targets))==L+n,"sample/target collision")
    check(all(rank(U,n,p)<=b for U in spaces),"sample rank exceeds b")
    orth=tuple(nullspace(U,n,p) for U in spaces)
    w=[None]*n
    degrees=[];last=prev=0
    for d in range(L+1):
        N=n*(d+1)
        A=[tuple(pow(t,k,p)*x%p for k in range(d+1) for x in v)
           for t,Us in zip(samples,orth) for v in Us]
        # The homogeneous constrained polynomial space is solved
        # directly. Evaluate its basis at each target and test axis
        # membership by augmented column-space rank.
        ker=nullspace(A,N,p)
        dim=len(ker)
        diff=dim-prev
        check(last<=diff<=n,"nonmonotone Hilbert differences")
        degrees.extend([d]*(diff-last))
        last=diff;prev=dim
        for h,x in enumerate(targets):
            if w[h] is not None:
                continue
            E=tuple(evaluate_coeffs(v,x,n,d,p) for v in ker)
            if rank(E+(axis(n,h),),n,p)==rank(E,n,p):
                w[h]=d
    check(len(degrees)==n and all(x is not None for x in w),"incomplete module recovery")
    check(sum(degrees)==sum(n-rank(U,n,p) for U in spaces),"degree sum mismatch")
    return tuple(degrees),tuple(w)


def loss_data(d,w,b,q):
    L=2*q-1
    N=tuple(sum(z<=t for z in w) for t in range(L))
    cap=tuple(sum(z+1 for z in d if z<=t)-L*max(0,sum(z<=t for z in d)-b)
              for t in range(L))
    tau=tuple(c-z for c,z in zip(cap,N))
    check(min(tau)>=0,"negative prefix slack")
    primary=tuple((z-q+1)**2 if z<L else q*q for z in d[:b])
    extra=tuple((L-z-1)*(L-z) if z<L else 0 for z in d[b:])
    delta=b*q*q-sum(max(0,L-z) for z in w)
    check(delta==sum(primary)+sum(extra)+sum(tau),"exact loss decomposition failed")
    check(delta>=0,"negative deficit")
    return delta,N,cap,tau,primary,extra


def span_rank(spaces,mask,n,p):
    rows=tuple(v for i,U in enumerate(spaces) if mask>>i&1 for v in U)
    return rank(rows,n,p)


def local_checks(q,b,n,p,samples,targets,spaces):
    L=len(samples)
    check(L==2*q-1,"not an odd assignment")
    d,w=module_data(samples,targets,spaces,n,b,p)
    delta,N,cap,tau,primary,extra=loss_data(d,w,b,q)
    # Independent actual span ranks, with caching for subset deletion.
    ranks={mask:span_rank(spaces,mask,n,p) for mask in range(1<<L)}
    qchecks=upper=essential=essential_positive=prefix=0
    for mask,D in ranks.items():
        h=mask.bit_count()
        # D_H <= B_s+(b-s)h for every primary prefix s.
        for s in range(b+1):
            check(D<=sum(x+1 for x in d[:s])+(b-s)*h,
                  "span bound for primary prefix failed")
            prefix+=1
        check(D<=b*q+delta,"upper span exceeds bq+delta")
        upper+=1
        if h==q:
            check(delta>=b*q-D,"q-subset rank loss exceeds actual deficit")
            qchecks+=1
        if h>=2:
            P=sum(D-ranks[mask^(1<<i)] for i in range(L) if mask>>i&1)
            check(N[h-2]<=D-P,"essential-sample interpolation count failed")
            if h>q and (h-q)**2>=h:
                check(delta>=P,"essential-sample loss exceeds actual deficit")
                essential+=1
                essential_positive+=P>0
    return delta,qchecks,upper,essential,essential_positive,prefix,d,w


def lagrange(nodes,t,p):
    out=[]
    for i,x in enumerate(nodes):
        num=den=1
        for j,z in enumerate(nodes):
            if i!=j:
                num=num*(t-z)%p;den=den*(x-z)%p
        out.append(num*pow(den,-1,p)%p)
    return tuple(out)


def grouped_spaces(samples,targets,sizes,n,p):
    # Each group has a polynomial Lagrange vector supported on its
    # target axes. Unequal q,q+1 groups realize loss exactly 1.
    groups=[]
    at=0
    for size in sizes:
        groups.append(tuple(range(at,at+size)));at+=size
    spaces=[]
    for t in samples:
        row=[]
        for group in groups:
            v=[0]*n
            for h,z in zip(group,lagrange(tuple(targets[h] for h in group),t,p)):
                v[h]=z
            row.append(tuple(v))
        spaces.append(tuple(row))
    return tuple(spaces)


def padding():
    # Actual maximizing extension by enumeration of every l-subset.
    # q=4,l=3,b=2,c=1, n=9 satisfies the adaptive hypothesis.
    q,l,b,n,p=4,3,2,9,11
    full=proper=choices=0
    examples=[]
    # Proper case: zero seed, a pool of nine independent axes.
    seed=((),)*q
    pool=tuple((axis(n,h),) for h in range(n))
    examples.append((seed,pool))
    # Full case: seed already covers the first eight axes.
    seed=tuple((axis(n,2*i),axis(n,2*i+1)) for i in range(q))
    examples.append((seed,pool))
    # A mixed pool with an overlapping rank-two space and coordinate lines.
    mixed=tuple(int(i in (0,1)) for i in range(n))
    examples.append((((),)*q,((mixed,axis(n,2)),)+pool))
    for seed,pool in examples:
        check(rank(tuple(v for U in pool for v in U),n,p)==n,"unused pool not spanning")
        candidates=tuple(combinations(range(len(pool)),l))
        def score(ind):
            return rank(tuple(v for U in seed+tuple(pool[i] for i in ind) for v in U),n,p)
        # Enumerate actual maximizing sets, including every tie.
        scores=tuple(score(ind) for ind in candidates)
        best=max(scores)
        for ind,D in zip(candidates,scores):
            if D!=best:
                continue
            choices+=1
            if D==n:
                full+=1
            else:
                proper+=1
                for i in ind:
                    rest=tuple(j for j in ind if j!=i)
                    check(score(rest)<D,"maximal proper extension has redundant added sample")
    check(full and proper,"padding corpus lacks full or proper case")
    return len(examples),choices,full,proper


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    rng=Random(306)
    try:
        if args.negative_fixture:
            q,b,n,p=3,2,7,13
            L=2*q-1
            samples=tuple(range(L));targets=tuple(range(L,L+n))
            U=list(grouped_spaces(samples,targets,(q,q),n,p))
            U[0]=U[0][:-1]
            d,w=module_data(samples,targets,tuple(U),n,b,p)
            delta,*_=loss_data(d,w,b,q)
            check(delta==0,f"negative fixture rejected: rank-drop loss {delta}, not zero")
            raise ValueError("negative fixture unexpectedly passed")
        cases=low=zero=positive=rankdrops=mixed=loss_two=0
        qtests=upper=essential=essential_positive=prefix=0
        for q,b,c,p,extra in ((3,2,1,13,4),(4,2,1,17,3),(5,2,1,23,1),(6,2,1,29,0),(5,3,2,31,0)):
            n=b*q+c;L=2*q-1
            samples=tuple(range(L));targets=tuple(range(L,L+n))
            F=grouped_spaces(samples,targets,(q,)*b,n,p)
            G=grouped_spaces(samples,targets,(q,)*(b-c)+(q+1,)*c,n,p)
            H=list(F);H[0]=H[0][:-1]
            examples=[(F,0),(G,c),(tuple(H),None)]
            for i in range(extra):
                if i==0:
                    U=tuple(tuple(axis(n,h) for h in rng.sample(range(n),rng.randrange(b+1)))
                            for _ in range(L))
                else:
                    U=tuple(tuple(tuple(rng.randrange(p) for _ in range(n))
                                  for _ in range(rng.randrange(b+1))) for _ in range(L))
                examples.append((U,None))
            for U,want in examples:
                delta,qt,up,es,ep,pr,d,w=local_checks(q,b,n,p,samples,targets,U)
                if want is not None:
                    check(delta==want,"explicit grouped-frame loss mismatch")
                cases+=1;zero+=delta==0;low+=delta==1;positive+=delta>0;loss_two+=delta==2
                qtests+=qt;upper+=up;essential+=es;essential_positive+=ep;prefix+=pr
                for E in U:
                    s=rank(E,n,p)
                    rankdrops+=s<b
                    mixed+=sum(rank(tuple(E)+(axis(n,h),),n,p)==s for h in range(n))<s
        check(zero and low and loss_two and rankdrops and mixed and essential_positive,
              "missing zero/low-loss, rank-drop, or essential case")
        a,c,f,p0=padding()
        print(f"Exact odd modules {cases}; zero loss {zero}; loss one {low}; loss two {loss_two}; positive loss {positive}; rank drops {rankdrops}; noncoordinate sample spaces {mixed}")
        print(f"q-subset rank-loss tests {qtests}; all-subset upper-span tests {upper}; primary-prefix span tests {prefix}")
        print(f"Essential-sample loss tests {essential}; nonzero essential counts {essential_positive}")
        print(f"Maximizing padding examples {a}; tied maxima {c}; full-span {f}; proper-span {p0}")
        print("PASS: finite adaptive-padding checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
