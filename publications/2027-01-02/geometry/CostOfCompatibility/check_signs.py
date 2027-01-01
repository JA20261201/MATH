#!/usr/bin/env python3
"""Finite exact rational checks of strict homogeneous feasibility.

Compare a direct Fourier–Motzkin solver with the principal Gram
adjugate test, an independent nonnegative-kernel feasibility solver,
and the symbolic epsilon-limit of adjugate/determinant polynomials.
Only the declared finite cases are tested. This is not a proof of the
alternative theorem, the projection formula, or arbitrary-size geometry.
"""
import argparse
import itertools
import math
import random
import sys
from fractions import Fraction as Q
from functools import lru_cache


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def matrix(rows):
    return tuple(tuple(Q(x) for x in row) for row in rows)


def dot(a,b):
    return sum((x*y for x,y in zip(a,b)), Q(0))


def eye(n):
    return tuple(tuple(Q(i==j) for j in range(n)) for i in range(n))


def transpose(A,n):
    return tuple(tuple(row[j] for row in A) for j in range(n))


def matmul(A,B,m):
    BT=transpose(B,m)
    return tuple(tuple(dot(row,col) for col in BT) for row in A)


def rref(A,n):
    rows=[list(row) for row in A]
    piv=[]
    pos=0
    for j in range(n):
        pivot=next((i for i in range(pos,len(rows)) if rows[i][j]!=0),None)
        if pivot is None:
            continue
        rows[pos],rows[pivot]=rows[pivot],rows[pos]
        v=rows[pos][j]
        rows[pos]=[x/v for x in rows[pos]]
        for i in range(len(rows)):
            if i!=pos and rows[i][j]:
                factor=rows[i][j]
                rows[i]=[a-factor*b for a,b in zip(rows[i],rows[pos])]
        piv.append(j)
        pos+=1
        if pos==len(rows):
            break
    return tuple(tuple(row) for row in rows),tuple(piv)


def rank(A,n):
    return len(rref(A,n)[1])


def inverse(A):
    n=len(A)
    rows=tuple(row+e for row,e in zip(A,eye(n)))
    reduced,piv=rref(rows,2*n)
    require(piv==tuple(range(n)),"attempted inversion of singular matrix")
    require(tuple(row[:n] for row in reduced)==eye(n),"inverse elimination mismatch")
    return tuple(row[n:] for row in reduced)


def nullspace(B,n):
    R,piv=rref(B,n)
    free=tuple(j for j in range(n) if j not in piv)
    basis=[]
    for j in free:
        v=[Q(0)]*n
        v[j]=Q(1)
        for i,p in enumerate(piv):
            v[p]=-R[i][j]
        basis.append(tuple(v))
    return tuple(basis)


@lru_cache(maxsize=None)
def projector(B,n):
    basis=nullspace(B,n)
    r=len(basis)
    if not r:
        P=tuple((Q(0),)*n for _ in range(n))
    else:
        N=transpose(basis,n)
        Gram=matmul(basis,N,r)
        P=matmul(matmul(N,inverse(Gram),r),basis,n)
    require(P==transpose(P,n),"projection not symmetric")
    require(matmul(P,P,n)==P,"projection not idempotent")
    require(all(dot(row,col)==0 for row in B for col in transpose(P,n)),
            "projection does not land in kernel")
    require(sum((P[i][i] for i in range(n)),Q(0))==r,
            "projection trace does not equal kernel dimension")
    return P,r


# Independent linear feasibility solver. A row (v,rhs) is v*x >= rhs.
# Multiplying by a positive scalar and deduplicating inequalities is exact.
def canonical(v,rhs):
    allv=tuple(v)+(rhs,)
    den=math.lcm(*(x.denominator for x in allv))
    integers=tuple(int(x*den) for x in allv)
    g=math.gcd(*(abs(x) for x in integers))
    if not g:
        return integers
    return tuple(x//g for x in integers)


def simplify(constraints):
    out=set()
    for v,rhs in constraints:
        if not any(v):
            if rhs>0:
                return None
            continue
        c=canonical(v,rhs)
        out.add(c)
    return tuple(sorted(out))


def fm_feasible(constraints,n):
    constraints=simplify(constraints)
    if constraints is None:
        return False
    # Coefficients are kept as integers after positive canonical scaling;
    # this is an exact Fourier–Motzkin elimination, not floating LP.
    for j in range(n-1,-1,-1):
        pos=[]
        neg=[]
        zero=[]
        for row in constraints:
            if row[j]>0:
                pos.append(row)
            elif row[j]<0:
                neg.append(row)
            else:
                zero.append((row[:j]+row[j+1:-1],row[-1]))
        for p in pos:
            for q in neg:
                # (-q_j)*p + p_j*q has coefficient zero at j.
                v=tuple((-q[j])*p[i]+p[j]*q[i] for i in range(j))
                rhs=(-q[j])*p[-1]+p[j]*q[-1]
                zero.append((v,rhs))
        constraints=simplify(zero)
        if constraints is None:
            return False
    return True


def equality_rows(B):
    out=[]
    for row in B:
        out.extend(((row,Q(0)),(tuple(-x for x in row),Q(0))))
    return out


def strict_feasible(B,C,n):
    # Finite homogeneous strict inequalities are feasible iff, after
    # positive rescaling, every strict left side is >=1.
    return fm_feasible(equality_rows(B)+[(row,Q(1)) for row in C],n)


def nonnegative_kernel(G):
    k=len(G)
    constraints=equality_rows(G)
    constraints.extend((row,Q(0)) for row in eye(k))
    constraints.append((tuple(Q(1) for _ in range(k)),Q(1)))
    return fm_feasible(constraints,k)


@lru_cache(maxsize=None)
def signed_perms(n):
    return tuple((p,(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))
                 for p in itertools.permutations(range(n)))


def determinant(A):
    n=len(A)
    out=Q(0)
    for p,sign in signed_perms(n):
        term=Q(sign)
        for i,j in enumerate(p):
            term*=A[i][j]
        out+=term
    return out


def minor(A,i,j):
    return tuple(tuple(v for k,v in enumerate(row) if k!=j)
                 for l,row in enumerate(A) if l!=i)


def adj(A):
    n=len(A)
    # Transposed cofactor matrix; det(empty)=1 covers singleton zeros.
    return tuple(tuple((-1)**(i+j)*determinant(minor(A,j,i))
                       for j in range(n)) for i in range(n))


def positive_principal_certificate(G):
    k=len(G)
    for size in range(1,k+1):
        for I in itertools.combinations(range(k),size):
            H=tuple(tuple(G[i][j] for j in I) for i in I)
            if rank(H,size)!=size-1:
                continue
            A=adj(H)
            if all(x>0 for row in A for x in row):
                # Check the actual strictly positive kernel vector:
                # principal PSD null vector extended by zero is in full kernel.
                v=[Q(0)]*k
                for i,row in zip(I,A):
                    v[i]=row[0]
                require(any(v) and all(x>=0 for x in v) and
                        all(dot(row,v)==0 for row in G),
                        "positive principal adjugate did not yield a full Gram kernel vector")
                return I
    return None


# Polynomial coefficients in increasing powers of epsilon. The empty
# tuple represents zero, and all arithmetic is exact over Q.
def trim(p):
    p=list(p)
    while p and p[-1]==0:
        p.pop()
    return tuple(p)


def padd(p,q):
    n=max(len(p),len(q))
    return trim((p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0)
                for i in range(n))


def pscale(a,p):
    return trim(a*x for x in p)


def pmul(p,q):
    if not p or not q:
        return ()
    out=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j]+=a*b
    return trim(out)


def pdet(A):
    out=()
    for p,sign in signed_perms(len(A)):
        term=(Q(sign),)
        for i,j in enumerate(p):
            term=pmul(term,A[i][j])
        out=padd(out,term)
    return out


def padj(A):
    n=len(A)
    return tuple(tuple(pscale((-1)**(i+j),pdet(minor(A,j,i)))
                       for j in range(n)) for i in range(n))


def lead(p):
    return next(((i,x) for i,x in enumerate(p) if x),None)


def rational_limit(num,den):
    d=lead(den)
    require(d is not None,"zero polynomial denominator")
    a=lead(num)
    if a is None or a[0]>d[0]:
        return Q(0)
    require(a[0]==d[0],"epsilon expression has a pole")
    return a[1]/d[1]


@lru_cache(maxsize=None)
def epsilon_data(B,n):
    Bt=transpose(B,n)
    BtB=matmul(Bt,B,n)
    H=tuple(tuple(trim((BtB[i][j],Q(i==j))) for j in range(n))
            for i in range(n))
    den=pdet(H)
    A=padj(H)
    # ε adj(B^T B + εI), retaining exact polynomial coefficients.
    numerator=tuple(tuple(pmul((Q(0),Q(1)),p) for p in row) for row in A)
    P=tuple(tuple(rational_limit(p,den) for p in row) for row in numerator)
    exact,kdim=projector(B,n)
    require(P==exact,"epsilon projection limit differs from nullspace projection")
    require(lead(den)[0]==kdim,"determinant leading epsilon order differs from nullity")
    return numerator,den


def epsilon_gram(B,C,n):
    numerator,den=epsilon_data(B,n)
    rows=[]
    for left in C:
        row=[]
        for right in C:
            p=()
            for i in range(n):
                for j in range(n):
                    p=padd(p,pscale(left[i]*right[j],numerator[i][j]))
            row.append(rational_limit(p,den))
        rows.append(tuple(row))
    return tuple(rows)


def check_case(n,B,C):
    P,kdim=projector(B,n)
    G=matmul(matmul(C,P,n),transpose(C,n),len(C))
    require(G==transpose(G,len(C)),"Gram matrix not symmetric")
    require(G==epsilon_gram(B,C,n),"Gram epsilon leading term mismatch")
    direct=strict_feasible(B,C,n)
    kernel=nonnegative_kernel(G)
    certificate=positive_principal_certificate(G)
    empty=certificate is not None
    require(empty==kernel== (not direct),
            f"alternative mismatch n={n}, B={B}, C={C}, "
            f"feasible={direct}, kernel={kernel}, certificate={certificate}")
    return direct,kdim,certificate


def record(stats,n,B,C):
    feasible,kdim,certificate=check_case(n,B,C)
    stats["cases"]+=1
    stats["feasible"]+=int(feasible)
    stats["empty"]+=int(not feasible)
    stats["zero_kernel_dim"]+=int(kdim==0)
    stats["no_inequalities"]+=int(len(C)==0)
    stats["gram_entries"]+=len(C)**2
    if certificate is not None:
        stats["sizes"][len(certificate)]=stats["sizes"].get(len(certificate),0)+1


def verify_cases():
    stats={"cases":0,"feasible":0,"empty":0,"zero_kernel_dim":0,
           "no_inequalities":0,"gram_entries":0,"sizes":{}}
    # Exhaustive small integer instances, including empty, zero, repeated
    # and sign-opposed rows. Extra k=3 when at most one equality in 2D.
    for n in (1,2):
        rows=tuple(itertools.product((-1,0,1),repeat=n))
        count=0
        for m in range(3):
            for B in itertools.product(rows,repeat=m):
                maxk=3 if n==1 or m<=1 else 2
                for k in range(maxk+1):
                    for C in itertools.product(rows,repeat=k):
                        record(stats,n,matrix(B),matrix(C))
                        count+=1
        print(f"Exhaustive n={n}: integer cases={count}, entries -1,0,1")
    # All 3D cases with at most one equality and one strict inequality,
    # and all no-equality cases with two strict inequalities.
    rows=tuple(itertools.product((-1,0,1),repeat=3))
    count=0
    for m in (0,1):
        for B in itertools.product(rows,repeat=m):
            for k in range(3 if m==0 else 2):
                for C in itertools.product(rows,repeat=k):
                    record(stats,3,matrix(B),matrix(C))
                    count+=1
    print(f"Exhaustive n=3: integer cases={count}, restricted row counts")
    # Selected exact adversarial examples: all-zero conditions, duplicate
    # equalities and columns, opposed strict inequalities, and a minimal
    # positive Gram relation of support three or four.
    crafted=(
        (2,((1,1),(2,2)),((1,-1),)),
        (2,((1,1),(2,2)),((1,-1),(-1,1))),
        (2,(),((1,0),(0,1),(-1,-1))),
        (3,(),((1,0,0),(0,1,0),(0,0,1),(-1,-1,-1))),
        (3,((0,0,0),(0,0,0)),((0,0,0),)),
        (3,((1,1,0),(2,2,0)),((1,-1,1),(1,-1,1))),
        (3,((1,1,1),),((1,0,0),(0,1,0),(0,0,1))),
        (3,((1,0,0),(0,1,0),(0,0,1)),()),
        (2,((Q(1,2),Q(1,2)),),((Q(1,3),Q(-1,4)),)),
    )
    for n,B,C in crafted:
        record(stats,n,matrix(B),matrix(C))
    # A reproducible rational stress set with singular/repeated data allowed.
    rng=random.Random(288)
    alphabet=tuple(Q(x) for x in (-2,-1,Q(-1,2),0,Q(1,2),1,2))
    for n in (3,4):
        for _ in range(120):
            m=rng.randrange(4)
            k=rng.randrange(5)
            B=tuple(tuple(rng.choice(alphabet) for _ in range(n)) for _ in range(m))
            C=tuple(tuple(rng.choice(alphabet) for _ in range(n)) for _ in range(k))
            record(stats,n,B,C)
    print(f"Crafted cases={len(crafted)}, seeded rational stress cases=240")
    print(f"Totals: cases={stats['cases']}, feasible={stats['feasible']}, "
          f"empty={stats['empty']}, zero-kernel={stats['zero_kernel_dim']}, "
          f"no-inequalities={stats['no_inequalities']}, Gram entries={stats['gram_entries']}")
    print("Positive adjugate certificate sizes: "+
          ",".join(f"{k}:{v}" for k,v in sorted(stats["sizes"].items())))
    require(stats["feasible"]>0 and stats["empty"]>0 and stats["no_inequalities"]>0 and
            stats["zero_kernel_dim"]>0 and all(k in stats["sizes"] for k in (1,2,3,4)),
            "missing required edge-case coverage")


def negative_fixture():
    feasible,_,I=check_case(1,(),matrix(((1,),(-1,))))
    require(feasible,"negative fixture rejected: opposed strict rows are infeasible")
    print("FAIL: negative fixture unexpectedly accepted",file=sys.stderr,flush=True)
    return 2


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    if args.negative_fixture:
        return negative_fixture()
    verify_cases()
    print("PASS: exact finite rational Gram/epsilon/feasibility replay only.")
    return 0


if __name__=="__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}",file=sys.stderr,flush=True)
        sys.exit(1)
