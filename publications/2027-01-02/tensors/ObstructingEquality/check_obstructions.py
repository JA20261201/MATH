#!/usr/bin/env python3
"""Finite equality, spanning, and integer-obstruction checks.

Polynomial target costs are computed by explicit affine linear systems,
independent of the claimed equality obstruction. Dense and coordinate
families plus perturbations are tested. This is bounded evidence, not
the general equality theorem or Fisher-type argument.
"""
import argparse
from itertools import combinations, combinations_with_replacement
from random import Random


def check(ok,message):
    if not ok:
        raise ValueError(message)


def rref(rows,n,p):
    rows=[list(v) for v in rows]
    at=0;piv=[]
    for j in range(n):
        i=next((i for i in range(at,len(rows)) if rows[i][j]%p),None)
        if i is None:
            continue
        rows[at],rows[i]=rows[i],rows[at]
        inv=pow(rows[at][j]%p,-1,p)
        rows[at]=[v*inv%p for v in rows[at]]
        for i,row in enumerate(rows):
            if i!=at and row[j]:
                c=row[j]
                rows[i]=[(x-c*y)%p for x,y in zip(row,rows[at])]
        piv.append(j);at+=1
        if at==len(rows):
            break
    return rows[:at],piv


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


def target_costs(samples,targets,spaces,n,b,p):
    L=len(samples)
    check(len(set(samples+targets))==L+n,"sample and target collision")
    check(all(rank(U,n,p)<=b for U in spaces),"sample rank exceeds b")
    orth=tuple(nullspace(U,n,p) for U in spaces)
    costs=[None]*n
    for degree in range(L+1):
        N=n*(degree+1)
        A=[tuple(pow(t,d,p)*x%p for d in range(degree+1) for x in v)
           for t,Us in zip(samples,orth) for v in Us]
        for h,x in enumerate(targets):
            if costs[h] is not None:
                continue
            evalrows=[tuple(pow(x,d,p)*int(i==j)%p
                            for d in range(degree+1) for i in range(n)) for j in range(n)]
            M=A+evalrows
            y=[0]*len(A)+[int(i==h) for i in range(n)]
            if rank(M,N,p)==rank([v+(w,) for v,w in zip(M,y)],N+1,p):
                costs[h]=degree
    check(all(w is not None for w in costs),"target degree recovery incomplete")
    return costs


def coordinate_condition(spaces,n,b,q,p):
    rows=tuple(v for U in spaces for v in U)
    s=rank(rows,n,p)
    if s!=b*q:
        return False
    hits=sum(rank(rows+(axis(n,h),),n,p)==s for h in range(n))
    return hits==s


def frame_spaces(b,q,c,p,samples,targets,rng,dense):
    n0=b*q;n=n0+c
    for _ in range(1000):
        y=tuple(tuple(rng.randrange(p) for _ in range(b)) if dense
                else tuple(int(i==h%b) for i in range(b)) for h in range(n0))
        M=tuple(tuple(pow(x,d,p)*v[i]%p for x,v in zip(targets[:n0],y))
                for d in range(q) for i in range(b))
        aug=[row+axis(n0,j) for j,row in enumerate(M)]
        R,piv=rref(aug,n0,p)
        if len(piv)==n0:
            G=tuple(tuple(row[n0:]) for row in R)
            break
    else:
        raise ValueError("cannot construct frame")
    spaces=[]
    for t in samples:
        cols=tuple(tuple(sum(G[h][d*b+i]*pow(t,d,p) for d in range(q))%p
                         for h in range(n0))+(0,)*c for i in range(b))
        spaces.append(cols)
    return tuple(spaces)


def local_checks():
    rng=Random(305)
    cases=zero=positive=qtests=mixed=drops=perturbed=0
    for q,p in ((2,11),(3,17)):
        b=2;c=1;n=b*q+c;L=2*q-1
        samples=tuple(range(L));targets=tuple(range(L,L+n))

        def test(spaces,expected_zero=False):
            nonlocal cases,zero,positive,qtests,mixed,drops
            w=target_costs(samples,targets,spaces,n,b,p)
            loss=b*q*q-sum(max(0,L-z) for z in w)
            check(loss>=0,"negative deficit loss")
            if expected_zero:
                check(loss==0,"frame should attain zero loss")
            cases+=1;zero+=loss==0;positive+=loss>0
            for U in spaces:
                d=rank(U,n,p)
                drops+=d<b
                mixed+=sum(rank(tuple(U)+(axis(n,h),),n,p)==d for h in range(n))<d
            if loss==0:
                for subset in combinations(spaces,q):
                    check(coordinate_condition(subset,n,b,q,p),
                          "zero-loss q-subtuple does not span bq coordinate axes")
                    qtests+=1
            return loss

        for dense in (False,True):
            for _ in range(4):
                F=frame_spaces(b,q,c,p,samples,targets,rng,dense)
                test(F,True)
                # One rank drop, and one genuine noncoordinate perturbation
                # in the direction of the omitted coordinate.
                altered=list(F);altered[0]=altered[0][:-1]
                perturbed+=test(tuple(altered))>0
                altered=list(F);u=altered[0][0]
                altered[0]=(u[:-1]+(1,),)+altered[0][1:]
                perturbed+=test(tuple(altered))>0
        for _ in range(36):
            F=tuple(tuple(tuple(rng.randrange(p) for _ in range(n))
                          for _ in range(rng.randrange(b+1))) for _ in range(L))
            test(F)
    check(zero and positive and mixed and drops and perturbed,"missing local check type")
    return cases,zero,positive,qtests,mixed,drops,perturbed


def fisher():
    # Exhaust every unordered pool of six coordinate 2-planes in 5D.
    # Repetitions are allowed; ordering cannot affect the property.
    n,b,q,m=5,2,2,6
    planes=tuple(sum(1<<h for h in H) for H in combinations(range(n),b))
    pools=spanning=obstructed=0
    for pool in combinations_with_replacement(planes,m):
        pools+=1
        union=0
        for U in pool:
            union|=U
        if union!=(1<<n)-1:
            continue
        spanning+=1
        check(any((U|V).bit_count()!=b*q for U,V in combinations(pool,q)),
              "Fisher obstruction failed in coordinate pool")
        obstructed+=1
    # Dense, mixed, and rank-deficient arbitrary pools; verify spanning
    # and the actual coordinate condition with rank tests.
    rng=Random(30501)
    random_pools=random_spanning=random_obstructed=0
    for q,p in ((2,11),(3,17)):
        b=2;n=b*q+1;m=n+q-1
        for kind in range(3):
            for _ in range(30):
                if kind==0:
                    pool=tuple(tuple(axis(n,h) for h in rng.sample(range(n),b))
                               for _ in range(m))
                elif kind==1:
                    pool=tuple(tuple(tuple(rng.randrange(p) for _ in range(n))
                                     for _ in range(b)) for _ in range(m))
                else:
                    pool=tuple(tuple(tuple(rng.randrange(p) for _ in range(n))
                                     for _ in range(rng.randrange(b+1))) for _ in range(m))
                random_pools+=1
                if rank(tuple(v for U in pool for v in U),n,p)<n:
                    continue
                random_spanning+=1
                check(any(not coordinate_condition(sub,n,b,q,p)
                          for sub in combinations(pool,q)),
                      "Fisher obstruction failed in mixed pool")
                random_obstructed+=1
    check(obstructed==spanning>0 and random_obstructed==random_spanning>0,
          "missing spanning pool")
    return pools,spanning,random_pools,random_spanning


def arithmetic():
    cases=regime=c1fails=0
    for a in range(1,9):
        for b in range(2,10):
            for q in range(2,9):
                for c in range(1,b):
                    n=b*q+c;r=a*b;K=a*(n-1)+1;B=K+a*(n-b)
                    U=B+(a*c*(b-c)+n-1)//n
                    A=2*q*r-U
                    RHS=b*r*q*(q+1)
                    cases+=1
                    if A>=0:
                        check(n*K+(b*q+1)*A<=RHS,
                              "rotating upper bound violates improved necessary inequality")
                        regime+=1
                    A1=2*q*r-(U-1)
                    if c==1 and A1>=0:
                        check(n*K+(b*q+1)*A1>RHS,
                              "c=1 preceding count not excluded")
                        c1fails+=1
    return cases,regime,c1fails


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            # Corrupt an actual equality frame by dropping one sample
            # vector, then deliberately claim its degree loss is still zero.
            b,q,c,p=2,2,1,11
            n=b*q+c;L=2*q-1
            samples=tuple(range(L));targets=tuple(range(L,L+n))
            F=list(frame_spaces(b,q,c,p,samples,targets,Random(305),True))
            F[0]=F[0][:-1]
            w=target_costs(samples,targets,tuple(F),n,b,p)
            loss=b*q*q-sum(max(0,L-z) for z in w)
            check(loss==0,f"negative fixture rejected: rank-drop frame has loss {loss}, not zero")
            raise ValueError("negative fixture unexpectedly passed")
        c,z,p,q,m,d,e=local_checks()
        x,s,y,t=fisher()
        A,R,F=arithmetic()
        print(f"Exact target-cost modules {c}; zero-loss {z}; positive-loss {p}; q-subtuple checks {q}")
        print(f"Noncoordinate sample spaces {m}; rank drops {d}; perturbed positive-loss frames {e}")
        print(f"Fisher coordinate pools {x}; spanning/obstructed {s}; random pools {y}; spanning/obstructed {t}")
        print(f"Arithmetic cases {A}; improved inequality regime checks {R}; c=1 preceding counts excluded {F}")
        print("PASS: finite obstruction checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
