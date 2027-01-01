#!/usr/bin/env python3
"""Finite exact replay of interpolation vs scalar support packing.

Prime-field arithmetic, explicit truncated word multiplication and
linear-algebra membership tests. In the single-letter support tests all subsets are tested when m<=9;
larger cases use deterministic sampled subsets and polynomial dual
witnesses. This is bounded evidence, not a general proof.
"""
import argparse
from itertools import combinations, product
from random import Random


def check(ok,message):
    if not ok:
        raise ValueError(message)


def prime(p):
    return p>=2 and all(p%d for d in range(2, int(p**0.5)+1))


def lagrange(nodes,x,p):
    weights=[]
    for i,t in enumerate(nodes):
        num=den=1
        for j,u in enumerate(nodes):
            if i!=j:
                num=num*(x-u)%p
                den=den*(t-u)%p
        weights.append(num*pow(den,-1,p)%p)
    return tuple(weights)


def mul(x,y,r,p):
    # Sparse noncommutative word multiplication (one fixed generator
    # occurs in these examples, but the order is retained explicitly).
    result={}
    for u,v in x.items():
        for w,z in y.items():
            word=u+w
            if len(word)<=r:
                coeff=(result.get(word,0)+v*z)%p
                if coeff:
                    result[word]=coeff
                else:
                    result.pop(word,None)
    return result


def matrix_rank(rows,p):
    pivots={}
    for row in rows:
        v=[x%p for x in row]
        for j,u in sorted(pivots.items()):
            if v[j]:
                c=v[j]
                v=[(x-c*y)%p for x,y in zip(v,u)]
        i=next((i for i,x in enumerate(v) if x),None)
        if i is not None:
            inv=pow(v[i],-1,p)
            pivots[i]=[(x*inv)%p for x in v]
    return len(pivots)


def tensor(row,a,p):
    return tuple(prodmod((row[i] for i in seq),p)
                 for seq in product(range(len(row)),repeat=a))


def prodmod(xs,p):
    z=1
    for x in xs:
        z=z*x%p
    return z


def nodes_for(a,b,n,p):
    k=(b+1)*a
    m=k*(n-1)+1
    check(prime(p) and n+m<=p,"field does not have enough distinct nodes")
    x=tuple(range(n))
    t=tuple(range(n,n+m))
    rows=tuple(lagrange(x,c,p) for c in t)
    check(len(set(t))==m and not set(x)&set(t),"nodes not disjoint")
    for h,z in enumerate(x):
        check(lagrange(x,z,p)==tuple(int(i==h) for i in range(n)),
              "Lagrange nodal identity failed")
    return k,m,x,t,rows


def diagonal(a,b,n,p,corrupt=False):
    k,m,x,t,rows=nodes_for(a,b,n,p)
    r=a*b
    read=[list(lagrange(t,z,p)) for z in x]
    if corrupt:
        read[0][0]=(read[0][0]+1)%p
    count=values=0
    for seq in product(range(n),repeat=k):
        top=[]
        for row in rows:
            pol={():1}
            for j,h in enumerate(seq):
                mon=() if j<a else (0,)
                factor={mon:row[h]} if row[h] else {}
                pol=mul(pol,factor,r,p)
            top.append(pol.get((0,)*r,0))
        for h,weights in enumerate(read):
            result=sum(c*v for c,v in zip(weights,top))%p
            target=int(all(i==h for i in seq))
            check(result==target,f"interpolated diagonal failed at {seq}, output {h}")
            values+=1
        count+=1
    return count,values


def poly_eval_roots(nodes,t,p):
    return prodmod((t-c for c in nodes),p)


def polynomial_witness(roots,a,n,x,p):
    # Expand the root polynomial. Represent each t^e on the tensor
    # coordinates via t^e = ∏_j (∑_h x_h^e_j s_h(t)),
    # where sum e_j=e and 0<=e_j<=n-1.
    poly=[1]
    for root in roots:
        q=[0]*(len(poly)+1)
        for i,c in enumerate(poly):
            q[i]=(q[i]-root*c)%p
            q[i+1]=(q[i+1]+c)%p
        poly=q
    seqs=tuple(product(range(n),repeat=a))
    functional=[0]*len(seqs)
    for e,c in enumerate(poly):
        powers=[]
        rem=e
        for _ in range(a):
            v=min(rem,n-1)
            powers.append(v)
            rem-=v
        check(rem==0,"polynomial degree exceeds scalar tensor span")
        for j,seq in enumerate(seqs):
            functional[j]=(functional[j]+c*prodmod(
                (pow(x[h],i,p) for h,i in zip(seq,powers)),p))%p
    return tuple(functional)


def scalar_support(a,b,n,p,rng):
    k,m,x,t,rows=nodes_for(a,b,n,p)
    d=a*(n-1)
    vectors=tuple(tensor(row,a,p) for row in rows)
    targets=tuple(tensor(lagrange(x,z,p),a,p) for z in x)
    # Exhaust every subset for small node counts. For larger systems
    # test all sizes, with deterministic samples; at least one subset
    # of minimal size at each h receives an explicit interpolation.
    if m<=9:
        subsets=[s for size in range(m+1) for s in combinations(range(m),size)]
        exhaustive=True
    else:
        subsets=sorted({tuple(sorted(rng.sample(range(m),size)))
                        for size in range(m+1) for _ in range(6)})
        exhaustive=False
    checks=lower=upper=explicit=0
    for sub in subsets:
        selected=tuple(vectors[i] for i in sub)
        base=matrix_rank(selected,p)
        expected_rank=min(len(sub),d+1)
        check(base==expected_rank,"scalar-power Vandermonde rank mismatch")
        for h,target in enumerate(targets):
            attainable=matrix_rank(selected+(target,),p)==base
            check(attainable==(len(sub)>=d+1),"minimum support rank test failed")
            checks+=1
            if len(sub)<=d:
                # Independent polynomial witness: a polynomial of degree
                # <=d vanishes at all selected nodes, not at x_h.
                roots=tuple(t[i] for i in sub)
                check(all(poly_eval_roots(roots,t[i],p)==0 for i in sub)
                      and poly_eval_roots(roots,x[h],p)!=0,
                      "invalid lower-support polynomial witness")
                functional=polynomial_witness(roots,a,n,x,p)
                check(all(sum(x*y for x,y in zip(functional,row))%p==0
                          for row in selected)
                      and sum(x*y for x,y in zip(functional,target))%p
                          == poly_eval_roots(roots,x[h],p),
                      "polynomial witness failed as scalar tensor functional")
                lower+=1
            elif len(sub)==d+1:
                # Construct weights directly on these nodes and check
                # every ordered coordinate of tensor power.
                chosen=tuple(t[i] for i in sub)
                weights=lagrange(chosen,x[h],p)
                coeff=tuple(sum(w*row[j] for w,row in zip(weights,selected))%p
                            for j in range(len(target)))
                check(coeff==target,"scalar interpolation representation failed")
                explicit+=1
                upper+=1
            else:
                upper+=1
    check(explicit>0,"no minimal-size interpolation tested")
    return exhaustive,len(subsets),checks,lower,upper,explicit,n*(d+1),m*b


def grouped(a,b,n,p):
    # Use all available letters (or n if n<b), with balanced groups.
    r,k=a*b,(b+1)*a
    d=a*(n-1)
    groups=tuple(tuple(range(i,n,b)) for i in range(min(n,b)))
    m=d+1+r*(max(map(len,groups))-1)
    check(prime(p) and m+n<=p,"insufficient field size for grouped test")
    x=tuple(range(n))
    t=tuple(range(n,n+m))
    read=[lagrange(t,h,p) for h in x]
    rows=[lagrange(x,u,p) for u in t]
    local=[]
    for u in t:
        bylabel={}
        for i,G in enumerate(groups):
            for h,w in zip(G,lagrange(G,u,p)):
                bylabel[h]={(i,):w}
        local.append(bylabel)
    count=values=0
    for seq in product(x,repeat=k):
        words=[]
        for row,letters in zip(rows,local):
            pol={():1}
            for j,h in enumerate(seq):
                factor={():row[h]} if j<a else letters[h]
                pol=mul(pol,factor,r,p)
            words.append(pol)
        for h,weights in enumerate(read):
            target=(h%b,)*r
            actual=sum(w*pol.get(target,0) for w,pol in zip(weights,words))%p
            check(actual==int(all(i==h for i in seq)),"grouped diagonal mismatch")
            values+=1
        count+=1
    check(m*(m-(d+1)+r)>=a*n*(d+1),"grouped sample bound mismatch")
    if n==2*b:
        check(n*(d+1)-m*b==b*(a*(b-1)+1)>0,"packing gap mismatch")
    return count,values,n*(d+1)>m*b


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            diagonal(1,1,3,11,True)
            raise ValueError("negative fixture unexpectedly passed")
        # Includes b=1,n=3 and b=2,n=7, where the total minimum
        # support demand exceeds m*b despite exact diagonal realization.
        cases=((1,1,2,7),(1,1,3,11),(2,1,3,17),(1,2,3,17),
               (1,2,7,31),(2,2,2,11),(3,1,2,11),(1,1,1,3))
        rng=Random(302)
        tuples=values=exhaust=sample=checks=lower=upper=explicit=0
        gaps=[]
        for a,b,n,p in cases:
            q,v=diagonal(a,b,n,p)
            tuples+=q
            values+=v
            full,s,c,l,u,e,demand,capacity=scalar_support(a,b,n,p,rng)
            if full:
                exhaust+=s
            else:
                sample+=s
            checks+=c
            lower+=l
            upper+=u
            explicit+=e
            if demand>capacity:
                gaps.append((a,b,n,demand,capacity))
        check(gaps,"corpus lacks support-packing gap")
        print(f"Prime-field constructions: {len(cases)}; basis tuples {tuples}; actual output identities {values}")
        print(f"Scalar subsets: exhaustive {exhaust}; sampled {sample}; target rank tests {checks}")
        print(f"Lower-support polynomial witnesses {lower}; sufficient supports {upper}; explicit minimal interpolations {explicit}")
        for a,b,n,demand,capacity in gaps:
            print(f"Packing gap (a={a},b={b},n={n}): total demand {demand} > m*b={capacity}")
        tests=((1,2,3,11),(1,2,4,11),(2,2,4,17),(1,3,6,17),(1,3,2,7))
        totals=[grouped(*test) for test in tests]
        u,v,w=map(sum,zip(*totals))
        print(f"Grouped constructions {len(tests)}; basis tuples {u}; output identities {v}; packing gaps {w}")
        print("PASS: finite interpolation checks only (not a general proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
