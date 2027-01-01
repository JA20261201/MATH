#!/usr/bin/env python3
"""Finite exact replay of near-slot shifts in noncommutative truncations.

Actual elements are sparse word polynomials over F_p, products concatenate
words in order and discard degrees above r. We test both directions,
higher-order perturbations, and independent direct-sum components.
A separate finite-vector-space test checks exceptional components, first
degree lifts, and the projected scalar-kernel coordinate-axis criterion.
No general field theorem, geometry, or rank-gap bound is proved by this run.
"""
import argparse
import itertools
import random
import sys


class VerificationError(Exception):
    pass


def require(condition,message):
    if not condition:
        raise VerificationError(message)


def poly(p,terms):
    result={}
    for w,a in terms:
        w=tuple(w)
        result[w]=(result.get(w,0)+a)%p
    return {w:a for w,a in result.items() if a}


def scale(p,z,u):
    return {w:(a*z)%p for w,a in u.items() if (a*z)%p}


def multiply(p,r,u,v):
    result={}
    for w,a in u.items():
        for z,b in v.items():
            if len(w)+len(z)>r:
                continue
            q=w+z  # No commutative reordering.
            result[q]=(result.get(q,0)+a*b)%p
    return {w:a for w,a in result.items() if a}


def product(p,r,slots):
    result={():1}
    for u in slots:
        result=multiply(p,r,result,u)
    return result


def degree(u,r):
    return {w:a for w,a in u.items() if len(w)==r}


def unit(p,z=1):
    return poly(p,(((),z),))


def first_degree(p,v):
    return poly(p,(((i,),a) for i,a in enumerate(v)))


def direct_top(p,r,slots):
    """Slot-major array, with a tuple of direct-sum components per slot."""
    m=len(slots[0])
    return tuple(degree(product(p,r,[u[c] for u in slots]),r) for c in range(m))


def near_pairs(k,radical):
    return tuple((j,t) for j in range(k) if j not in radical for t in radical
                 if all(i not in radical for i in range(min(j,t)+1,max(j,t))))


def shift_component(p,r,slots,radical,j,t,z):
    require(j not in radical and t in radical and len(radical)==r,
            "invalid scalar/radical position assignment")
    require(all(i not in radical for i in range(min(j,t)+1,max(j,t))),
            "shift crosses another pure radical")
    require(all(() not in slots[i] for i in radical),
            "pure radical slot has a scalar term")
    old=degree(product(p,r,[u for i,u in enumerate(slots) if i!=j]),r)
    # Independent top-degree count: exactly r pure radical slots each
    # contribute degree one, the remaining slots only their constants.
    degree_counted=degree(product(p,r,[degree(u,1) if i in radical else unit(p,u.get((),0))
                                       for i,u in enumerate(slots) if i!=j]),r)
    require(old==degree_counted,"top-degree counting mismatch")
    new=list(slots)
    new[j]=degree(slots[t],1)
    new[t]=unit(p,z)
    actual=degree(product(p,r,new),r)
    require(actual==scale(p,z,old),
            f"near-shift top-word mismatch p={p},r={r},j={j},t={t},z={z}")
    return bool(old)


def exhaustive_shifts():
    total=left=right=nonzero=0
    r,k=2,4
    for p in (2,3,5):
        # Four radical possibilities include a genuine degree-two
        # perturbation. The scalar-designated slots may also be pure
        # radical or zero, and the deleted j slot is unrestricted.
        rv=[{},poly(p,(((0,),1),)),poly(p,(((1,),1),)),
            poly(p,(((0,),1),((1,),1),((0,1),1)))]
        sv=[{},unit(p),poly(p,(((),1),((0,),1),((1,0),1))),
            poly(p,(((),p-1),((1,),1)))]
        count=0
        for rad_tuple in itertools.combinations(range(k),r):
            rad=set(rad_tuple)
            for slots in itertools.product(*(rv if i in rad else sv for i in range(k))):
                for j,t in near_pairs(k,rad):
                    for z in sorted({0,1,p-1}):
                        nonzero+=shift_component(p,r,slots,rad,j,t,z)
                        left+=int(t<j)
                        right+=int(t>j)
                        total+=1
                        count+=1
        print(f"Exhaustive F{p}: k=4, r=2, weighted near-shifts={count}")
    print(f"Exhaustive totals: cases={total}, left={left}, right={right}, "
          f"nonzero old top={nonzero}")
    require(left>0 and right>0 and nonzero>0,"exhaustive shift coverage incomplete")


def random_poly(rng,p,r,radical,b):
    terms=[]
    if not radical:
        terms.append(((),rng.randrange(p)))
    for _ in range(4):
        d=rng.randrange(1,r+1)
        terms.append((tuple(rng.randrange(b) for _ in range(d)),rng.randrange(p)))
    return poly(p,terms)


def random_direct(rng,p,r,a,m,b):
    k=r+a
    rad=set(rng.sample(range(k),r))
    j,t=rng.choice(near_pairs(k,rad))
    slots=tuple(tuple(random_poly(rng,p,r,i in rad,b) for _ in range(m))
                for i in range(k))
    return slots,rad,j,t


def stress_direct_shifts():
    rng=random.Random(293)
    count=nonzero=left=right=0
    for p in (2,3,5,7):
        for _ in range(100):
            r=rng.randrange(1,5)
            a=rng.randrange(1,4)
            m=rng.randrange(2,5)
            slots,rad,j,t=random_direct(rng,p,r,a,m,3)
            gamma=tuple(rng.randrange(p) for _ in range(m))
            old=direct_top(p,r,[u for i,u in enumerate(slots) if i!=j])
            new=list(slots)
            new[j]=tuple(degree(u,1) for u in slots[t])
            new[t]=tuple(unit(p,z) for z in gamma)
            actual=direct_top(p,r,new)
            expected=tuple(scale(p,z,u) for z,u in zip(gamma,old))
            require(actual==expected,"direct-sum near-shift mismatch")
            nonzero+=sum(bool(u) for u in old)
            left+=int(t<j)
            right+=int(t>j)
            count+=1
    print(f"Direct-sum stress: cases={count}, left={left}, right={right}, "
          f"nonzero old component tops={nonzero}; independent component multipliers PASS")


# Finite vector-space replay. Matrices have rows of coefficient vectors.
def dot(p,u,v):
    return sum(a*b for a,b in zip(u,v))%p


def rref(p,A,n):
    rows=[list(row) for row in A]
    pivots=[]
    q=0
    for j in range(n):
        i=next((i for i in range(q,len(rows)) if rows[i][j]%p),None)
        if i is None:
            continue
        rows[q],rows[i]=rows[i],rows[q]
        inv=pow(rows[q][j],-1,p)
        rows[q]=[(a*inv)%p for a in rows[q]]
        for i in range(len(rows)):
            if i!=q:
                z=rows[i][j]%p
                rows[i]=[(a-z*b)%p for a,b in zip(rows[i],rows[q])]
        pivots.append(j)
        q+=1
        if q==len(rows):
            break
    return tuple(pivots)


def kernel(p,A,n):
    return tuple(v for v in itertools.product(range(p),repeat=n)
                 if all(dot(p,row,v)==0 for row in A))


def project(v,indices):
    return tuple(v[i] for i in indices)


def span_vectors(p,vs,dim):
    out={(0,)*dim}
    for v in vs:
        out={tuple((a+t*b)%p for a,b in zip(x,v)) for x in out for t in range(p)}
    return out


def check_axis_projection(p,S,m,D):
    C=tuple(c for c in range(m) if c not in D)
    ker=kernel(p,S,m)
    projection={project(v,C) for v in ker}
    columns=tuple(tuple(row[c] for row in S) for c in range(m))
    Dspan=span_vectors(p,[columns[c] for c in D],len(S))
    yes=no=0
    for i,c in enumerate(C):
        e=tuple(int(j==i) for j in range(len(C)))
        actual=e in projection
        # An axis in π_C ker S is equivalent to its scalar column
        # belonging to the span of the omitted D columns.
        require(actual==(columns[c] in Dspan),"projected-kernel axis criterion mismatch")
        if actual: yes+=1
        else: no+=1
    return ker,C,yes,no


def verify_exceptional_components():
    rng=random.Random(29301)
    cases=axes_yes=axes_no=lifts=moved_nonzero=0
    for p in (2,3,5):
        for _ in range(40):
            m=3
            b=2
            # V is the kernel of arbitrary equations on m first-degree
            # blocks. Discard components of pivot coordinates.
            A=tuple(tuple(rng.randrange(p) for _ in range(m*b)) for _ in range(rng.randrange(4)))
            piv=rref(p,A,m*b)
            D=set(j//b for j in piv)
            C=tuple(c for c in range(m) if c not in D)
            require(len(D)<=len(piv),"too many exceptional components")
            V=kernel(p,A,m*b)
            coordinates=tuple(c*b+j for c in C for j in range(b))
            projection={project(v,coordinates):v for v in V}
            require(len(projection)==p**len(coordinates),
                    "discarded-pivot-component projection is not onto")
            # Independently choose scalar-coordinate map S_t, and check
            # every surviving component axis in the projected kernel.
            S=tuple(tuple(rng.randrange(p) for _ in range(m)) for _ in range(rng.randrange(4)))
            ker,CC,yes,no=check_axis_projection(p,S,m,D)
            require(CC==C,"inconsistent complement")
            axes_yes+=yes
            axes_no+=no
            if not C:
                continue
            r=rng.randrange(1,4)
            a=rng.randrange(1,3)
            slots,rad,j,t=random_direct(rng,p,r,a,m,b)
            old=direct_top(p,r,[u for i,u in enumerate(slots) if i!=j])
            # Lift each one-component old first-degree vector through V.
            # The D components of the lift are not prescribed.
            for index,c in enumerate(C):
                desired=tuple(slots[t][comp].get((letter,),0) if comp==c else 0
                              for comp in C for letter in range(b))
                z=projection[desired]
                lifted=tuple(first_degree(p,z[comp*b:(comp+1)*b]) for comp in range(m))
                require(all(dot(p,row,z)==0 for row in A),"invalid first-degree lift")
                for gamma in ker:
                    # The element at t is the scalar-only component vector gamma.
                    new=list(slots)
                    new[j]=lifted
                    new[t]=tuple(unit(p,x) for x in gamma)
                    actual=direct_top(p,r,new)
                    require(all(actual[other]=={} for other in C if other!=c),
                            "lift produced unwanted surviving-component top word")
                    require(actual[c]==scale(p,gamma[c],old[c]),
                            "lift/near-shift changed selected surviving-component top word")
                    moved_nonzero+=bool(actual[c])
                    lifts+=1
                    if gamma[c] and all(gamma[other]==0 for other in C if other!=c):
                        e=tuple(int(i==index) for i in range(len(C)))
                        scaled=tuple(x*pow(gamma[c],-1,p)%p for x in gamma)
                        require(project(scaled,C)==e and
                                all(dot(p,row,scaled)==0 for row in S),
                                "nonzero projected isolated scalar failed to lift the axis")
            cases+=1
    require(axes_yes>0 and axes_no>0 and moved_nonzero>0,
            "exceptional-component stress failed to exercise both axis outcomes")
    print(f"Exceptional component stress: tested systems=120, nonempty complements={cases}, "
          f"projected axes yes={axes_yes}, no={axes_no}, actual lift/shift checks={lifts}, "
          f"nonzero selected top={moved_nonzero}")


def crossing_counterexample():
    p,r=3,2
    # j=0, choose t=2 despite the intervening pure radical x at 1.
    x=poly(p,(((0,),1),))
    y=poly(p,(((1,),1),))
    old=degree(product(p,r,[x,y]),r)
    new=degree(product(p,r,[y,x,unit(p)]),r)
    require(old=={(0,1):1} and new=={(1,0):1},"crossing control construction failed")
    return old,new


def negative_fixture():
    old,new=crossing_counterexample()
    require(old==new,"negative fixture rejected: crossing a pure radical reorders xy to yx")
    print("FAIL: negative fixture unexpectedly accepted",file=sys.stderr,flush=True)
    return 2


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    if args.negative_fixture:
        return negative_fixture()
    exhaustive_shifts()
    stress_direct_shifts()
    verify_exceptional_components()
    old,new=crossing_counterexample()
    require(old!=new,"crossing control unexpectedly agrees")
    print("Crossing control: xy versus yx rejected")
    print("PASS: finite exact noncommutative-word and projected-kernel replay only.")
    return 0


if __name__=="__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}",file=sys.stderr,flush=True)
        sys.exit(1)
