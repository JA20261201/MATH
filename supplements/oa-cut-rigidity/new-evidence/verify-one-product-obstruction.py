#!/usr/bin/env python3
"""Exact small-instance checks of necessary complementary and face equations.
They do NOT establish global CP-rank lower bounds or replace the proof."""
from itertools import product, combinations
from math import isqrt


def pairs_with_product(e, d):
    assert e != 0
    out=[]
    for a in range(1,isqrt(abs(e))+1):
        if e%a==0:
            for x,y in ((a,e//a),(e//a,a),(-a,-e//a),(-e//a,-a)):
                if x*x+y*y<d*d:
                    out.append((x,y))
    return sorted(set(out))


def all_face_minors(U, D):
    for i,j in combinations(range(D),2):
        a,b=1<<i,1<<j
        for x in range(1<<D):
            if x&(a|b)==0:
                yield U[x]*U[x|a|b]-U[x|a]*U[x|b]


def check_nonzero(D,p,b,q):
    d,Q=p**b,p**q
    M=d*Q
    full=(1<<D)-1
    paired=[u for u in range(1,full) if u < (full^u)]
    end_pairs=0
    candidates=0
    nodes=0
    pruned=0
    congruent=0
    zero_case=0
    for r0,r1 in product(range(1-d,d),repeat=2):
        left=d*d-r0*r0-r1*r1-1
        if left<0:
            continue
        x,y=d+r0,d+r1
        for c in [1,2]:
            e=x*y-c*M
            # Each complementary pair must have product e.
            if abs(e)*2*len(paired)>left:
                continue
            end_pairs+=1
            if e==0:
                assert c==1 and q==b and x==y==d
                zero_case+=1
                continue
            pair_opts=pairs_with_product(e,d)
            if not pair_opts:
                continue
            cost_min=min(a*a+b*b for a,b in pair_opts)
            U=[None]*(1<<D)
            U[0]=x;U[full]=y
            touched=[[] for _ in U]
            for i,j in combinations(range(D),2):
                a,b_=1<<i,1<<j
                for w in range(1<<D):
                    if w&(a|b_)==0:
                        face=(w,w|a|b_,w|a,w|b_)
                        for z in face:touched[z].append(face)
            def go(i,left):
                nonlocal candidates,congruent,nodes,pruned
                if i==len(paired):
                    candidates+=1
                    minors=list(all_face_minors(U,D))
                    if any(m%M for m in minors):
                        return
                    congruent+=1
                    # No such array survives the all-face congruence in the
                    # nonzero-product case. The algebraic proof is general.
                    raise AssertionError((D,p,b,q,U,e,minors))
                for a,z in pair_opts:
                    c=a*a+z*z
                    if c+cost_min*(len(paired)-i-1)>left:
                        continue
                    w=paired[i]
                    U[w]=a;U[w^full]=z
                    nodes+=1
                    bad=False
                    for face in touched[w]+touched[w^full]:
                        values=[U[e] for e in face]
                        if any(v is None for v in values):continue
                        p0,p1,p2,p3=values
                        if (p0*p1-p2*p3)%M:
                            bad=True
                            break
                    if bad:pruned+=1
                    else:go(i+1,left-c)
                    U[w]=None;U[w^full]=None
            go(0,left)
    print(f'D={D} p={p} b={b} q={q}: {end_pairs} endpoint/multiple choices, '
          f'{nodes} product-pair branch extensions, {pruned} exact local-congruence rejections, {candidates} complete arrays; '
          f'{congruent} surviving local congruences; {zero_case} zero-product cases')


def check_zero_val(D,b):
    # v_p(0 endpoint)=v_p(1 endpoint)=b; all mixed valuations 0 or 2b.
    tested=0
    for increments in product((-b,b),repeat=D):
        if sum(increments)!=0:
            continue
        tested+=1
        vals=[b+sum(inc for i,inc in enumerate(increments) if w>>i&1)
              for w in range(1, (1<<D)-1)]
        assert any(v not in (0,2*b) for v in vals)
    print(f'D={D}, b={b}: {tested} endpoint-balanced valuation step vectors excluded')


if __name__=='__main__':
    for D in [3,4,5]:
        for p,b,q in [(2,1,1),(2,2,2),(2,3,3),(2,4,4),
                       (2,3,4),(2,4,5),(2,4,6),(3,1,1),(3,2,2),(5,1,1)]:
            check_nonzero(D,p,b,q)
    for D in range(3,11):
        check_zero_val(D,3)
