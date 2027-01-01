#!/usr/bin/env python3
"""Exact rational replay of the split-node interpolation construction.

For the boundary of the simplex on n=2..5 labels, construct two distinct
ordinary-node support candidates per label, a dummy node, and actual
pairwise-distinct rational monic polynomials satisfying Eisenstein at one
good prime. Their evaluation-ratio vectors kill every chosen facet
representative difference after a common power. Verify the rational
valuation projections, support obstruction and normalized norm ratios.

This is a finite explicit rational/lattice computation. Eisenstein's
irreducibility criterion and the gluing/Picard/normalization interpretation
are mathematical inputs, not proved by this script. It does not enumerate
arbitrary curves, prove base-change norm theory, or prove the general theorem.
"""
import argparse
import itertools
import math
import sys
from fractions import Fraction as Q


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def is_prime(p):
    if p < 2:
        return False
    for k in range(2, math.isqrt(p)+1):
        if p % k == 0:
            return False
    return True


def primes_from(start):
    p=max(2,start)
    while True:
        if is_prime(p):
            yield p
        p+=1


def prime_factors(n):
    n=abs(n)
    require(n>0,"zero has no prime factorization")
    result=set()
    k=2
    while k*k<=n:
        if n%k==0:
            result.add(k)
            while n%k==0:
                n//=k
        k+=1
    if n>1:
        result.add(n)
    return result


def vp(x,p):
    """p-adic valuation of a nonzero rational."""
    x=Q(x)
    require(x!=0,"valuation of zero")
    u=abs(x.numerator)
    v=x.denominator
    e=0
    while u%p==0:
        e+=1
        u//=p
    while v%p==0:
        e-=1
        v//=p
    return e


def modp(x,p):
    x=Q(x)
    require(x.denominator%p!=0,"rational denominator divisible by good prime")
    return (x.numerator*pow(x.denominator,-1,p))%p


def unit(dim,j):
    return tuple(int(i==j) for i in range(dim))


def vec_add(a,b):
    return tuple(x+y for x,y in zip(a,b))


def vec_scale(k,v):
    return tuple(k*x for x in v)


def vec_sub(a,b):
    return vec_add(a,vec_scale(-1,b))


def support(v):
    return {j for j,a in enumerate(v) if a}


def cross(pair,z):
    a,b=pair
    require(a!=z and b!=z,"cross ratio at its own node")
    return (a-z)/(b-z)


def gamma_for(nodes,i):
    a,b=nodes[i]
    return tuple(Q(1) if j==i else cross(pair,a)*cross(pair,b)
                 for j,pair in enumerate(nodes))


def choose_good_prime(marks):
    # Distinct marked residues and p-1 > number of marks ensure all
    # cross-ratios are p-units and leave a free interpolation parameter.
    for p in primes_from(len(marks)+3):
        if any(x.denominator%p==0 for x in marks):
            continue
        residues={modp(x,p) for x in marks}
        if len(residues)==len(marks):
            c=next(a for a in range(p) if a not in residues)
            return p,c


def boundary_data(n):
    dim=n  # facet f omits label f
    facets=tuple(tuple(i for i in range(n) if i!=f) for f in range(n))
    incidence=tuple(tuple(f for f in range(n) if f!=i) for i in range(n))
    anchors=tuple(J[0] for J in incidence)
    ts=tuple(itertools.islice(primes_from(2),4*n))
    nodes=((Q(0),Q(1)),)+tuple((Q(ts[2*i],ts[2*i]-1),Q(ts[2*i+1],ts[2*i+1]-1))
                              for i in range(2*n))
    marks=tuple(x for pair in nodes for x in pair)
    require(len(set(marks))==4*n+2,"marked rational points overlap")
    p,c=choose_good_prime(marks)

    # All non-own cross-ratio prime factors, not just their products.
    used=set(ts)|{p}
    for j,pair in enumerate(nodes):
        for i,other in enumerate(nodes):
            if i==j:
                continue
            for z in other:
                value=cross(pair,z)
                used |= prime_factors(value.numerator)|prime_factors(value.denominator)
    fresh=(q for q in primes_from(2) if q not in used)
    maps=[{} for _ in nodes]
    own_prime={}
    for i in range(1,2*n+1):
        vertex=(i-1)//2
        a=anchors[vertex]
        maps[0][ts[2*(i-1)]]=unit(dim,a)
        maps[0][ts[2*(i-1)+1]]=unit(dim,a)
        for f in incidence[vertex]:
            if f==a:
                continue
            q=next(fresh)
            own_prime[i,f]=q
            maps[i][q]=vec_sub(unit(dim,f),unit(dim,a))
    return facets,incidence,anchors,nodes,marks,p,c,maps,own_prime


def project(ratios,maps,dim):
    result=(0,)*dim
    for value,mp in zip(ratios,maps):
        require(value!=0,"zero gluing scalar")
        for prime,v in mp.items():
            result=vec_add(result,vec_scale(vp(value,prime),v))
    return result


def verify_projection_geometry(n,incidence,anchors,nodes,maps):
    # Individual branch directions at every intended support: on the
    # dummy node each contributes the anchor; all other coordinates
    # have zero contribution through their fresh-prime maps.
    for i in range(1,2*n+1):
        vertex=(i-1)//2
        anchor=unit(n,anchors[vertex])
        for z in nodes[i]:
            vector=tuple(Q(1) if j==i else cross(pair,z)
                         for j,pair in enumerate(nodes))
            require(project(vector,maps,n)==anchor,
                    f"branch anchor projection mismatch at support {i}")
            for j,ratio in enumerate(vector):
                if j>0 and j!=i:
                    require(all(vp(ratio,p)==0 for p in maps[j]),
                            "non-own cross ratio contributes at a fresh prime")
        expected_directions={vec_sub(unit(n,f),anchor) for f in incidence[vertex]
                             if f!=anchors[vertex]}
        require(set(maps[i].values())==expected_directions,
                "own-prime directions do not generate the required incidence space")
        for v in maps[i].values():
            require(support(v)<=set(incidence[vertex]) and sum(v)==0,
                    "own direction outside incidence or wrong mass")
    # Any candidate section with positive branch orders m,n therefore
    # projects to a vector supported on J with sum m+n>0.
    # This excludes a nonface for every possible order, not just a
    # bounded search. Check the underlying incidence relation for all subsets.
    counts=[0,0]
    for mask in range(1<<n):
        chosen=[i for i in range(n) if mask&(1<<i)]
        common=set(range(n))
        for i in chosen:
            common.intersection_update(incidence[i])
        is_face=mask!=(1<<n)-1
        require(bool(common)==is_face,"boundary face/support mismatch")
        counts[0 if is_face else 1]+=1
    return tuple(counts)


def add_poly(f,g):
    out=[Q(0)]*max(len(f),len(g))
    for i,c in enumerate(f): out[i]+=c
    for i,c in enumerate(g): out[i]+=c
    return out


def scale_poly(a,f):
    return [a*c for c in f]


def mul_poly(f,g):
    out=[Q(0)]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            out[i+j]+=a*b
    return out


def eval_poly(f,x):
    result=Q(0)
    for coefficient in reversed(f):
        result=result*x+coefficient
    return result


def prod(values):
    result=Q(1)
    for value in values:
        result*=value
    return result


def interpolation_basis(xs):
    lagrange=[]
    vanishing=[Q(1)]
    for x in xs: vanishing=mul_poly(vanishing,[-x,Q(1)])
    for i,x in enumerate(xs):
        numerator=[Q(1)]
        for j,y in enumerate(xs):
            if j!=i:
                numerator=mul_poly(numerator,[-y,Q(1)])
        denominator=prod(x-y for j,y in enumerate(xs) if j!=i)
        lagrange.append(scale_poly(1/denominator,numerator))
    return tuple(lagrange),vanishing


def eisenstein_poly(R,p,c,marks,lagrange,vanishing,index):
    """Monic P(X) = X^(p-1)+pG(X), with X=t-c."""
    d=p-1
    xs=tuple(x-c for x in marks)
    values=tuple(y for ratio in R for y in (abs(ratio)**d,Q(1)))
    require(d>len(xs),"too-small good prime for the free interpolation term")
    require(all(vp(x,p)==0 for x in xs),"shifted mark is not a p-unit")
    require(all(vp(y,p)==0 for y in values),"wanted value is not a p-unit")
    ordinates=tuple((y-x**d)/p for x,y in zip(xs,values))
    require(all(y.denominator%p!=0 for y in ordinates),
            "Fermat interpolation ordinate is not p-integral")
    G=[Q(0)]
    for y,L in zip(ordinates,lagrange):
        G=add_poly(G,scale_poly(y,L))
    require(all(a.denominator%p!=0 for a in G),"interpolation not p-integral")
    require(vp(vanishing[0],p)==0,"free parameter cannot control constant term")
    shift=next(a for a in range(p) if (modp(G[0],p)+a*modp(vanishing[0],p))%p!=0)
    # The free term has degree len(marks), while the interpolant has
    # smaller degree. Different shifts modulo separate p-sized intervals
    # make every polynomial distinct, even at the same Eisenstein prime.
    k=shift+p*(index+1)
    G=add_poly(G,scale_poly(Q(k),vanishing))
    P=scale_poly(Q(p),G)+[Q(0)]*(d-len(G))+[Q(1)]
    require(len(P)==d+1 and P[-1]==1,"wrong monic degree")
    require(all(a==0 or vp(a,p)>=1 for a in P[:-1]),"Eisenstein divisibility failed")
    require(vp(P[0],p)==1,"Eisenstein constant term failed")
    require(all(eval_poly(P,x)==y for x,y in zip(xs,values)),"exact interpolation failed")
    return tuple(P),values


def check_section(nodes,i,d,target,c,P=None):
    """Evaluate the actual branch-order-d section after removing its unit."""
    root_a,root_b=nodes[i]

    def value(z):
        numerator=(z-root_a)**d*(z-root_b)**d
        if P is None:
            return numerator
        denominator=eval_poly(P,z-c)
        require(denominator!=0,"deleted polynomial vanishes at a marked branch")
        return numerator/denominator

    for j,(a,b) in enumerate(nodes):
        sa,sb=value(a),value(b)
        require((sa==0)==(j==i) and (sb==0)==(j==i),
                "section vanishes at the wrong marked node")
        require(sa==target[j]**d*sb,
                "actual section does not satisfy common gluing scalar")
    return len(nodes)


def verify_boundary(n,negative=False):
    facets,J,anchors,nodes,marks,p,c,maps,own_prime=boundary_data(n)
    d=p-1
    faces,nonfaces=verify_projection_geometry(n,J,anchors,nodes,maps)
    gammas={i:gamma_for(nodes,i) for i in range(1,2*n+1)}
    xs=tuple(x-c for x in marks)
    lagrange,vanishing=interpolation_basis(xs)
    require(all(a.denominator%p!=0 for L in lagrange for a in L),
            "Lagrange basis not p-integral")
    polynomials=set()
    relation_count=interpolation_checks=norm_checks=representatives=section_checks=0
    for f,face in enumerate(facets):
        reps={}
        for vertex in face:
            for i in (2*vertex+1,2*vertex+2):
                gamma=list(gammas[i])
                if f!=anchors[vertex]:
                    gamma[i]=Q(own_prime[i,f]**2)
                gamma=tuple(gamma)
                require(project(gamma,maps,n)==vec_scale(2,unit(n,f)),
                        f"facet representative projects incorrectly f={f}, i={i}")
                reps[i]=gamma
                representatives+=1
        ref_i,ref=next(iter(reps.items()))
        section_checks+=check_section(nodes,ref_i,d,ref,c)
        for i,gamma in tuple(reps.items())[1:]:
            R=tuple(x/y for x,y in zip(gamma,ref))
            require(project(R,maps,n)==(0,)*n,"facet difference has nonzero projection")
            P,values=eisenstein_poly(R,p,c,marks,lagrange,vanishing,relation_count)
            if negative and relation_count==0:
                # Deliberately corrupt a required value; the actual
                # polynomial must not pass the interpolation check.
                corrupt=values[0]+1
                require(eval_poly(P,xs[0])==corrupt,
                        "negative fixture rejected: corrupted interpolation value")
            require(P not in polynomials,"duplicate deleted irreducible polynomial")
            polynomials.add(P)
            ratios=tuple(eval_poly(P,a-c)/eval_poly(P,b-c) for a,b in nodes)
            require(ratios==tuple(r**d for r in R),
                    "deleted unit does not equal the powered facet difference")
            # This verifies the numerical norm formula for a root:
            # product over all conjugates is P(a)/P(b). Since P is
            # irreducible, divide its valuations by deg(P)=d. The
            # norm theorem itself and its algebraic-extension use are external.
            require(project(ratios,maps,n)==(0,)*n,"unit destroys projection obstruction")
            for ratio,r,mp in zip(ratios,R,maps):
                for q in mp:
                    require(Q(vp(ratio,q),d)==vp(r,q),"normalized norm valuation mismatch")
                    norm_checks+=1
            # Both section orders are now d; own gluing coordinates are
            # unrestricted because the section vanishes on both branches.
            # Multiplication by the evaluated polynomial unit makes
            # gamma^d and ref^d differ exactly on every marked scalar.
            require(tuple(y**d*z for y,z in zip(ref,ratios))==
                    tuple(x**d for x in gamma),"actual powered facet equality failed")
            section_checks+=check_section(nodes,i,d,ref,c,P)
            relation_count+=1
            interpolation_checks+=len(marks)
    require(relation_count==n*(2*n-3),"unexpected number of facet relations")
    print(f"n={n}: nodes={len(nodes)}, facets={len(facets)}, faces={faces}, nonfaces={nonfaces}, "
          f"prime={p}, degree={d}, representatives={representatives}")
    print(f"  distinct Eisenstein polynomials={len(polynomials)}, exact evaluations={interpolation_checks}, "
          f"powered facet equalities={relation_count}, norm valuations={norm_checks}, "
          f"actual section gluing checks={section_checks}")
    return relation_count,interpolation_checks,norm_checks,section_checks


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    if args.negative_fixture:
        verify_boundary(3,negative=True)
        print("FAIL: negative fixture unexpectedly accepted",file=sys.stderr,flush=True)
        return 2
    totals=[0,0,0,0]
    for n in range(2,6):
        result=verify_boundary(n)
        totals=[a+b for a,b in zip(totals,result)]
    print(f"Totals: distinct deleted polynomials={totals[0]}, evaluations={totals[1]}, "
          f"norm valuations={totals[2]}, actual section gluing checks={totals[3]}")
    print("PASS: finite rational interpolation/projection replay; no general geometric proof.")
    return 0


if __name__=="__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}",file=sys.stderr,flush=True)
        sys.exit(1)
