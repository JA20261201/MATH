#!/usr/bin/env python3
"""Finite F2 replay for the periodic-marker single-gate construction.

Checks all deletions against all centers at bounded parameters. For
(a,b)=(3,4) computes exact sparse coefficient residuals on the
adapted tensor basis and verifies each correction's scalar supports.
No dense tensor or exponential product of all correction factors is
materialized. This is a finite check, not a general theorem.
"""
import argparse
from itertools import combinations, product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def dot(a,b):
    return (a&b).bit_count()%2


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            j = x.bit_length()-1
            if j in pivots:
                x ^= pivots[j]
            else:
                pivots[j] = x
                break
    return len(pivots)


def geometry(a,b,corrupt=False):
    q,k = b+1,(b+1)*a
    check(a>=3 and b>=a+1,"wrong parameter range")
    blocks = tuple(j//a for j in range(k))
    markers = frozenset(g*a+1 for g in range(q))
    I = tuple(frozenset(range(g*a,(g+1)*a)) for g in range(q))
    letters = [j%(a+1) for j in range(k)]
    if corrupt:
        letters[0]=a
    W = tuple(tuple(letters[j] for j in range(k) if j not in group) for group in I)
    check(len(set(W))==q,"duplicate centers")
    return blocks,markers,I,tuple(letters),W


def distance_checks(a,b,corrupt=False):
    blocks,markers,I,v,W = geometry(a,b,corrupt)
    q,k=b+1,len(v)
    sets = comparisons = tight = marked = 0
    for jtuple in combinations(range(k),a):
        J=frozenset(jtuple)
        u = tuple(v[j] for j in range(k) if j not in J)
        m = len(J&markers)
        sets += 1
        marked += bool(m)
        for h in range(q):
            if J == I[h]:
                check(u==W[h],"canonical center mismatch")
                continue
            distance=sum(x!=y for x,y in zip(u,W[h]))
            check(distance>=m,"periodic marker distance bound failed")
            comparisons += 1
            tight += distance==m
    return sets,comparisons,tight,marked


def local_basis(b,g,v):
    """Input e_g plus preimages R^{-1}(e_i) of the b letters.

    For h!=g, x_h restricted to radical input is one of the linear
    forms v^*, v^*+z_i^* (i!=v), as specified. We invert this by
    explicit finite dual searches, not assuming independence.
    """
    labels=tuple(h for h in range(b+1) if h!=g)
    forms=(1<<v,)+tuple((1<<v)|(1<<i) for i in range(b) if i!=v)
    check(rank(forms)==b and all(dot(f,1<<v)==1 for f in forms),
          "invalid inverse forms")
    cols=tuple(sum(dot(f,1<<i)<<h for h,f in zip(labels,forms)) for i in range(b))
    basis=cols+(1<<g,)
    check(rank(basis)==b+1,"singular adapted basis")
    u=((1<<(b+1))-1)^(1<<g)
    check(cols[v]==u,"baseline radical vector not nonowner sum")
    dual=tuple(next(z for z in range(1<<(b+1))
                    if all(dot(z,x)==int(i==j) for j,x in enumerate(basis)))
               for i in range(b+1))
    check(dual[b]==1<<g,"owner dual mismatch")
    check(all(dot(dual[i],u)==0 for i in range(b+1) if i!=v),
          "changed-letter dual does not annihilate nonowner sum")
    return basis,dual


def residual_checks(a,b):
    blocks,markers,I,v,W=geometry(a,b)
    q,k,r=b+1,len(v),a*b
    bases,duals=zip(*(local_basis(b,g,w) for g,w in zip(blocks,v)))
    scalar_rows=[{1<<g} for g in blocks]
    correction_marker_rows=[set() for _ in range(k)]
    slices=main_coeffs=desired_coeffs=residual=canonical=other=swaps=0
    nonzero_markers=0
    for js in combinations(range(k),a):
        J=frozenset(js)
        rad=tuple(j for j in range(k) if j not in J)
        baseline=tuple(v[j] for j in rad)
        removed=tuple(sorted(J&markers))
        need=len(removed)
        for h in range(q):
            slices+=1
            # Only one main coefficient on the radical word basis:
            # coefficient of W_h, readout of the prescribed component.
            main={W[h]}
            desired=set()
            if J==I[h]:
                # Actual coordinate x_h in every radical position,
                # evaluated independently on the explicit input basis.
                allowed=[tuple(i for i in range(b) if bases[j][i]>>h&1)
                         for j in rad]
                desired=set(product(*allowed))
                check(baseline in desired and baseline==W[h],
                      "canonical all-u residual was not zero")
            else:
                # Some g!=h has a scalar input e_g in the J slice.
                check(any(blocks[j]!=h for j in J),"noncanonical diagonal slice")
            main_coeffs+=len(main)
            desired_coeffs+=len(desired)
            diff=main^desired
            residual+=len(diff)
            if J==I[h]:
                canonical+=len(diff)
            else:
                other+=len(diff)
            for word in diff:
                D=tuple(j for j,x,y in zip(rad,word,baseline) if x!=y)
                check(len(D)>=need,"not enough changed positions to move deleted markers")
                incoming=D[:need]
                T=(J-frozenset(removed))|frozenset(incoming)
                check(len(T)==a and not (T&J&markers),"retained a deleted marker")
                idx=[b]*k
                for j,i in zip(rad,word):
                    idx[j]=i
                # Every factor entry is the original dual basis form,
                # scalar or radical according to T. Verify actual support
                # of that coefficient with the explicit vector pairings.
                for j in range(k):
                    row=duals[j][idx[j]]
                    support=tuple(dot(row,z) for z in bases[j])
                    check(sum(support)==1 and support[idx[j]]==1,
                          "correction does not select its original basis monomial")
                    if j in T:
                        u=((1<<q)-1)^(1<<blocks[j])
                        check(dot(row,u)==0,"correction scalar sees nonowner sum")
                        scalar_rows[j].add(row)
                        if j in markers:
                            check(dot(row,1<<blocks[j])==0,
                                  "correction scalar breaks the owner gate")
                            correction_marker_rows[j].add(row)
                check(sum(j not in T for j in range(k))==r,
                      "correction has wrong radical degree")
                swaps+=need
                nonzero_markers+=bool(need)
    # Simultaneous global gate and axis checks using the actual union
    # of every scalar row in every sparse correction.
    for j,rows in enumerate(scalar_rows):
        own=1<<blocks[j]
        R=rank(rows)
        check(own in rows,"main owner row lost")
        for h in range(q):
            check((rank(tuple(rows)+(1<<h,))==R)==(h==blocks[j]),
                  "joint scalar span contains an unintended axis")
        if j in markers:
            rivals=correction_marker_rows[j]
            check(rank(tuple(rivals)+(own,))==rank(rivals)+1,
                  "actual marker gate is not separating")
    check(canonical and other and swaps and nonzero_markers,
          "correction corpus lacks required cases")
    return (slices,main_coeffs,desired_coeffs,residual,canonical,other,swaps,
            nonzero_markers,sum(len(scalar_rows[j]) for j in range(k)))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--negative-fixture",action="store_true")
    args=p.parse_args()
    try:
        if args.negative_fixture:
            distance_checks(3,4,True)
            raise ValueError("negative fixture unexpectedly passed")
        for a,b in ((3,4),(3,5),(4,5),(4,6)):
            n,c,e,m=distance_checks(a,b)
            print(f"a={a},b={b}: deletion sets {n}; center comparisons {c}; tight {e}; with markers {m}")
        s,mc,dc,r,g,o,sw,nm,rows=residual_checks(3,4)
        print(f"a=3,b=4 exact sparse residual: {s} slices; main {mc}, desired {dc}, residual {r} (canonical {g}, other {o})")
        print(f"Correction supports {r}; moved scalars {sw} across {nm} residual coefficients")
        print(f"Global actual scalar row types across 15 slots: {rows}; axes and all 5 gates verified")
        print("PASS: finite distance/residual checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
