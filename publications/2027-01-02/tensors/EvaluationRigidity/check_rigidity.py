#!/usr/bin/env python3
"""Finite prime-field replay of the minimal two-sided moment family.

Polynomial computations are exact, coefficientwise. Rank-one
conditions are checked across all mode flattenings. The tiny F5 case
enumerates every matrix-valued moment solution and compares the result
with the diagonal-scaling formula. Not an unbounded proof.
"""
import argparse
from itertools import combinations, product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def trim(v):
    v=list(v)
    while v and v[-1]==0:
        v.pop()
    return tuple(v)


def add(A,B,p):
    return trim(((A[i] if i<len(A) else 0)+(B[i] if i<len(B) else 0))%p
                for i in range(max(len(A),len(B))))


def scale(A,c,p):
    return trim(c*x%p for x in A)


def mul(A,B,p):
    if not A or not B:
        return ()
    ans=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            ans[i+j]=(ans[i+j]+x*y)%p
    return trim(ans)


def evalpoly(A,z,p):
    out=0
    for c in reversed(A):
        out=(out*z+c)%p
    return out


def roots(nodes,p):
    A=(1,)
    for x in nodes:
        A=mul(A,((-x)%p,1),p)
    return A


def product_excluding(nodes,index,p):
    return roots(nodes[:index]+nodes[index+1:],p)


def lagrange_polys(nodes,p):
    return tuple(scale(A,pow(evalpoly(A,x,p),-1,p),p)
                 for i,x in enumerate(nodes)
                 for A in (product_excluding(nodes,i,p),))


def product_poly(factors,p):
    A=(1,)
    for f in factors:
        A=mul(A,f,p)
    return A


def family(a,n,p,x,t,scalings=None):
    D=a*(n-1)
    check(len(x)==n and len(t)==2*D+1 and len(set(x+t))==len(x+t),
          "wrong or overlapping node sets")
    P,Q=roots(t,p),roots(x,p)
    L=lagrange_polys(x,p)
    desired=tuple(-evalpoly(P,z,p)*evalpoly(product_excluding(x,h,p),z,p)%p
                  for h,z in enumerate(x))
    if scalings is None:
        # Deterministic nonconstant choices of units in the first a
        # modes; choose the final mode to enforce the prescribed product.
        scalings=tuple(tuple(1+((i+2)*(h+3))%(p-1) for h in range(n))
                       for i in range(a))
    tail=tuple(desired[h]*pow(prodmod((s[h] for s in scalings),p),-1,p)%p
               for h in range(n))
    scales=tuple(scalings)+(tail,)
    check(all(prodmod((f[h] for f in scales),p)==desired[h] for h in range(n)),
          "prescribed scaling product failed")
    polys=tuple(tuple(scale(L[h],f[h],p) for h in range(n)) for f in scales)
    # Every factor is primitive: Lagrange polynomials form a partition
    # of unity; scaling each by a unit preserves that combination.
    for fs,ss in zip(polys,scales):
        total=()
        for f,s in zip(fs,ss):
            total=add(total,scale(f,pow(s,-1,p),p),p)
        check(total==(1,),"nonprimitive polynomial vector factor")
    coords=tuple(product(range(n),repeat=a+1))
    N={idx:product_poly((polys[i][h] for i,h in enumerate(idx)),p) for idx in coords}
    T=[]
    for c,z in enumerate(t):
        den=evalpoly(product_excluding(t,c,p),z,p)*evalpoly(Q,z,p)%p
        check(den!=0,"zero sample denominator")
        T.append(tuple(evalpoly(N[idx],z,p)*pow(den,-1,p)%p for idx in coords))
    return D,coords,N,tuple(T)


def prodmod(xs,p):
    z=1
    for x in xs:
        z=z*x%p
    return z


def verify(a,n,p):
    D=a*(n-1)
    x=tuple(range(n))
    t=tuple(range(n,n+2*D+1))
    check(t[-1]<p,"prime field too small")
    D,coords,N,T=family(a,n,p,x,t)
    nodes=t+x
    excluded=tuple(product_excluding(nodes,j,p) for j in range(len(nodes)))
    moments=numerators=minors=0
    for j in range(D+1):
        for i,idx in enumerate(coords):
            target=sum(pow(z,j,p) for h,z in enumerate(x) if all(g==h for g in idx))%p
            actual=sum(pow(z,j,p)*row[i] for z,row in zip(t,T))%p
            check(actual==target,"moment identity failed")
            moments+=1
            # Partial-fraction numerator: sum of each prescribed
            # sample residue and each negated target residue times
            # product of all other denominator factors.
            num=()
            for c,z in enumerate(t):
                num=add(num,scale(excluded[c],pow(z,j,p)*T[c][i]%p,p),p)
            for h,z in enumerate(x):
                if all(g==h for g in idx):
                    num=add(num,scale(excluded[len(t)+h],-pow(z,j,p),p),p)
            expected=mul((0,)*j+(1,),N[idx],p)
            check(num==expected,"coefficientwise residue numerator mismatch")
            numerators+=1
    # Every 2x2 minor across every mode flattening, as polynomials.
    for axis in range(a+1):
        rest=tuple(product(range(n),repeat=a))
        def entry(i,others):
            return N[others[:axis]+(i,)+others[axis:]]
        for u,v in combinations(range(n),2):
            for c,d in combinations(rest,2):
                check(mul(entry(u,c),entry(v,d),p)==mul(entry(u,d),entry(v,c),p),
                      "nonzero polynomial rank-one minor")
                minors+=1
    return moments,numerators,minors


def rank_le_one(M,p):
    return (M[0]*M[3]-M[1]*M[2])%p==0


def solve_two(x,t,tail,p):
    # j=0 target I; j=1 target diag(x0,x1). Solve entrywise.
    targets0=(1,0,0,1)
    targets1=(x[0],0,0,x[1])
    A=[];B=[]
    for i,(v,w) in enumerate(zip(targets0,targets1)):
        if tail is not None:
            v=(v-tail[i])%p
            w=(w-t[2]*tail[i])%p
        alpha=(t[1]*v-w)*pow((t[1]-t[0])%p,-1,p)%p
        beta=(v-alpha)%p
        A.append(alpha);B.append(beta)
    return (tuple(A),tuple(B)) if tail is None else (tuple(A),tuple(B),tail)


def check_moments_exact(T,x,t,p):
    for j in (0,1):
        want=(pow(x[0],j,p),0,0,pow(x[1],j,p))
        got=tuple(sum(pow(t0,j,p)*row[i] for t0,row in zip(t,T))%p for i in range(4))
        check(got==want,"matrix enumeration produced non-solution")


def tiny():
    p=5;x=(0,1);t2=(2,3);t3=(2,3,4)
    unique=solve_two(x,t2,None,p)
    check_moments_exact(unique,x,t2,p)
    check(not all(rank_le_one(M,p) for M in unique),"rank-one m=2 counterexample failed")
    solutions=set()
    count=0
    for tail in product(range(p),repeat=4):
        T=solve_two(x,t3,tail,p)
        check_moments_exact(T,x,t3,p)
        count+=1
        if all(rank_le_one(M,p) for M in T):
            solutions.add(T)
    scaling=set()
    for s in product(range(1,p),repeat=2):
        _,_,_,T=family(1,2,p,x,t3,(s,))
        check_moments_exact(T,x,t3,p)
        check(all(rank_le_one(M,p) for M in T),"non-rank-one scaling family")
        scaling.add(T)
    check(solutions==scaling,"F5 exhaustive rank-one solutions differ from scaling family")
    return count,len(solutions),len(scaling)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--negative-fixture",action="store_true")
    args=p.parse_args()
    try:
        if args.negative_fixture:
            x,t=(0,1),(2,3,4)
            _,_,_,T=family(1,2,5,x,t)
            damaged=(((T[0][0]+1)%5,)+T[0][1:],)+T[1:]
            check_moments_exact(damaged,x,t,5)
            raise ValueError("negative fixture unexpectedly passed")
        cases=((1,2,5),(2,2,11),(3,2,11),(1,3,11),(2,3,17),(3,3,17))
        m=num=minor=0
        for a,n,p in cases:
            q,r,s=verify(a,n,p)
            m+=q;num+=r;minor+=s
        count,solutions,scalings=tiny()
        print(f"Polynomial scaling families: {len(cases)}; moment identities {m}; coefficientwise numerator identities {num}")
        print(f"Exact polynomial flattening minors: {minor}")
        print(f"F5 m=2: unique moment solution, no simultaneous rank-one matrices")
        print(f"F5 m=3: all {count} moment solutions enumerated; rank<=1 {solutions}; distinct scaling-family solutions {scalings}")
        print("PASS: finite moment/rigidity checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
