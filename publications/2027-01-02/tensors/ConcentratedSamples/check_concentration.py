#!/usr/bin/env python3
"""Finite concentration replay (C307).

Exact polynomial constraint RREF and Hilbert-difference routines are
adapted from our own check_adaptive.py. Test the new essential-set
square-loss claim directly on actual subspaces, and separately check
the aggregate integer inequality. This is not an unbounded proof.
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


def square_loss(q,b,n,p,samples,targets,spaces,expected=None,require_essential=None):
    L=len(samples)
    check(L==2*q-1,"not an odd assignment")
    d,w=module_data(samples,targets,spaces,n,b,p)
    delta,*_=loss_data(d,w,b,q)
    ranks={mask:span_rank(spaces,mask,n,p) for mask in range(1<<L)}
    tests=essential=sharp=large=0
    for mask,D in ranks.items():
        h=mask.bit_count()
        ell=h-q
        if not 1<=ell<=q-1:
            continue
        tests+=1
        is_essential=all(D>ranks[mask^(1<<i)] for i in range(L) if mask>>i&1)
        if is_essential:
            check(delta>=ell*ell,"essential-set square-loss inequality failed")
            essential+=1
            sharp+=delta==ell*ell
            large+=ell*ell>h
    if expected is not None:
        check(delta==expected,"explicit Lagrange-group square loss not attained")
    if require_essential is not None:
        # The explicitly designated first h sample positions must all
        # be essential. This also independently detects corruption.
        mask=(1<<require_essential)-1
        D=ranks[mask]
        check(all(D>ranks[mask^(1<<i)] for i in range(require_essential)),
              "designated exact-family sample set is not all essential")
        check(D<n,"designated exact-family span is not proper")
    return delta,tests,essential,sharp,large


def local_cases():
    rng=Random(307)
    cases=exact=tests=essential=sharp=large=rankdrops=mixed=0

    def run(q,b,n,p,U,expected=None,H=None):
        nonlocal cases,exact,tests,essential,sharp,large,rankdrops,mixed
        L=2*q-1;samples=tuple(range(L));targets=tuple(range(L,L+n))
        check(L+n<=p,"field too small")
        d,t,e,s,l=square_loss(q,b,n,p,samples,targets,U,expected,H)
        cases+=1;exact+=expected is not None
        tests+=t;essential+=e;sharp+=s;large+=l
        for E in U:
            k=rank(E,n,p)
            rankdrops+=k<b
            mixed+=sum(rank(tuple(E)+(axis(n,h),),n,p)==k for h in range(n))<k

    # Attaining examples: one group of size q+ell, b-1 groups of
    # size q, and a spare axis. The first h samples in that group
    # evaluate degree<h Lagrange basis at h distinct points.
    for q,b,ell,p in ((3,2,1,17),(3,2,2,17),(4,2,1,19),(4,2,2,19),
                      (4,2,3,23),(5,2,2,23),(5,2,3,29),(5,2,4,29),
                      (6,2,5,31),(4,3,3,29)):
        L=2*q-1;n=b*q+ell+1
        s=tuple(range(L));x=tuple(range(L,L+n))
        U=grouped_spaces(s,x,(q+ell,)+(q,)*(b-1),n,p)
        run(q,b,n,p,U,ell*ell,q+ell)
    # Mixed and coordinate sample spaces, including actual rank drops.
    for q,b,n,p in ((3,2,7,13),(4,2,9,17),(5,2,11,23)):
        L=2*q-1
        for i in range(4):
            if i<2:
                U=tuple(tuple(axis(n,h) for h in rng.sample(range(n),rng.randrange(b+1)))
                        for _ in range(L))
            else:
                U=tuple(tuple(tuple(rng.randrange(p) for _ in range(n))
                              for _ in range(rng.randrange(b+1))) for _ in range(L))
            run(q,b,n,p,U)
    check(exact and sharp and large and rankdrops and mixed,
          "missing equality, large-square, rank-drop, or mixed sample coverage")
    return cases,exact,tests,essential,sharp,large,rankdrops,mixed


def nondecreasing_lists(length,budget,minimum=0):
    if length==0:
        yield ()
        return
    for v in range(minimum,budget//length+1):
        for tail in nondecreasing_lists(length-1,budget-v,v):
            yield (v,)+tail


def aggregate():
    # Lists contain p=ceil(A/2) nonnegative integer residual weights.
    # Symmetry allows exhaustive enumeration of nondecreasing lists.
    tests=sharp=larger=0
    for q in range(3,11):
        for ell in range(1,(q-1)//2+1):
            d=q-1-2*ell
            cap=min(ell*ell,d*d//2)
            if cap==0:
                continue
            for A in range(1,7):
                p=(A+1)//2
                epsilon=ell*A-1
                for v in nondecreasing_lists(p,epsilon):
                    check(sum(v)<=epsilon<ell*A,"invalid exhaustive list")
                    total=sum(max(0,q-1-u)**2 for u in v)
                    # All admissible c are bounded by cap; testing the
                    # largest tests the strongest inequality.
                    check(total>=cap*A,"aggregate concentration bound failed")
                    tests+=1
                    sharp+=total==cap*A
    rng=Random(3071)
    for q in (11,12,19,20,31,40):
        for ell in range(1,(q-1)//2+1):
            d=q-1-2*ell
            cap=min(ell*ell,d*d//2)
            if cap==0:
                continue
            for A in (11,20,21,50,101):
                p=(A+1)//2;epsilon=ell*A-1
                # Test balanced boundary budgets, extreme
                # concentration, and seeded arbitrary distributions.
                base,R=divmod(epsilon,p)
                examples=[(base,)*(p-R)+(base+1,)*R,(epsilon,)+(0,)*(p-1)]
                for _ in range(4):
                    v=[0]*p
                    for j in range(epsilon):
                        v[rng.randrange(p)]+=1
                    examples.append(tuple(v))
                for v in examples:
                    check(sum(v)<=epsilon<ell*A,"invalid large list")
                    total=sum(max(0,q-1-u)**2 for u in v)
                    check(total>=cap*A,"large aggregate concentration bound failed")
                    larger+=1
                    sharp+=total==cap*A
    check(tests>0 and larger>0,"missing aggregate cases")
    return tests,larger,sharp


def negative_fixture():
    q,b,ell,p=4,2,3,23
    L=2*q-1;n=b*q+ell+1
    s=tuple(range(L));x=tuple(range(L,L+n))
    U=list(grouped_spaces(s,x,(q+ell,q),n,p))
    # Keep distinct sample nodes but duplicate one actual sample
    # subspace, destroying essentiality of the designated h-set.
    U[-1]=U[0]
    square_loss(q,b,n,p,s,x,tuple(U),require_essential=q+ell)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            negative_fixture()
            print("ERROR: negative fixture unexpectedly passed")
            return 2
        c,e,t,s,sh,l,rd,m=local_cases()
        a,b,z=aggregate()
        print(f"Exact odd modules {c}; explicit square-attaining families {e}; rank drops {rd}; noncoordinate spaces {m}")
        print(f"h-subset tests {t}; all-essential sets {s}; sharp square loss {sh}; essential cases with ell^2>h {l}")
        print(f"Aggregate nondecreasing lists {a}; larger boundary/random lists {b}; exact equality cases {z}")
        print("PASS: finite concentration checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
