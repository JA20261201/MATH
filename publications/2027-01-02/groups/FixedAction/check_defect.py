#!/usr/bin/env python3
"""C314: finite checks of H^1 restriction defects for cyclic p-groups.
All computations over prime fields. Direct degree-one cocycle systems
are compared with a rank/intersection formula using commuting nilpotents.
Not a general proof, nor a claim of novelty. No nonstdlib dependencies.
"""
import argparse
from itertools import product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def eye(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def mv(A,x,p):
    check(all(len(row)==len(x) for row in A),"matrix/vector dimension mismatch")
    return tuple(sum(a*b for a,b in zip(row,x))%p for row in A)


def mm(A,B,p):
    # Matrix multiplication with sparsity in A.
    if not A:
        return ()
    check(all(len(row)==len(B) for row in A),"matrix dimension mismatch")
    n=len(B[0]) if B else 0
    out=[]
    for row in A:
        z=[0]*n
        for c,v in zip(row,B):
            if c:
                for j,w in enumerate(v):
                    z[j]=(z[j]+c*w)%p
        out.append(tuple(z))
    return tuple(out)


def addvec(x,y,p):
    check(len(x)==len(y),"vector dimension mismatch")
    return tuple((a+b)%p for a,b in zip(x,y))


def subvec(x,y,p):
    check(len(x)==len(y),"vector dimension mismatch")
    return tuple((a-b)%p for a,b in zip(x,y))


def scalevec(x,c,p):
    return tuple(a*c%p for a in x)


def rref(rows,n,p):
    A=[list(v) for v in rows]
    at=0;piv=[]
    for j in range(n):
        i=next((i for i in range(at,len(A)) if A[i][j]%p),None)
        if i is None:
            continue
        A[at],A[i]=A[i],A[at]
        c=pow(A[at][j]%p,-1,p)
        A[at]=[v*c%p for v in A[at]]
        for i,row in enumerate(A):
            if i!=at and row[j]:
                c=row[j]
                A[i]=[(x-c*y)%p for x,y in zip(row,A[at])]
        piv.append(j);at+=1
        if at==len(A):
            break
    return tuple(tuple(v) for v in A[:at]),tuple(piv)


def nullspace(rows,n,p):
    R,piv=rref(rows,n,p)
    out=[]
    for j in range(n):
        if j not in piv:
            v=[0]*n;v[j]=1
            for i,k in enumerate(piv):
                v[k]=-R[i][j]%p
            out.append(tuple(v))
    return tuple(out)


def transpose(A):
    return tuple(zip(*A))


def span_basis(rows,n,p):
    return rref(rows,n,p)[0]


import random

def zero(n):
    return ((0,)*n,)*n


def plus(A,B,p):
    return tuple(addvec(a,b,p) for a,b in zip(A,B))


def minus(A,B,p):
    return tuple(subvec(a,b,p) for a,b in zip(A,B))


def power(A,k,p):
    out=eye(len(A))
    for _ in range(k):
        out=mm(out,A,p)
    return out


def cyclic_norm(A,k,p):
    # Literal sum of the action of every element of a cyclic group.
    out=zero(len(A))
    for j in range(k):
        out=plus(out,power(A,j,p),p)
    return out


def is_p_power(k,p):
    if k<2:
        return False
    while k%p==0:
        k//=p
    return k==1


def rank(rows,n,p):
    return len(span_basis(rows,n,p))


def image(A,rows,p):
    return tuple(mv(A,v,p) for v in rows)


def inter_dim(A,B,n,p):
    return rank(A,n,p)+rank(B,n,p)-rank(tuple(A)+tuple(B),n,p)


def contains(A,B,n,p):
    # span A contains span B
    return rank(tuple(A)+tuple(B),n,p)==rank(A,n,p)


def generator_data(N,T,p,r,s):
    n=len(N)
    P,Q=plus(eye(n),N,p),plus(eye(n),T,p)
    NP,NQ=cyclic_norm(P,r,p),cyclic_norm(Q,s,p)
    U=minus(P,eye(n),p)
    V=minus(Q,eye(n),p)
    K=nullspace(NP,n,p)
    B=transpose(U)
    # Fixed local classes: u in Z^1(P,M) and Q u-u = (P-1) w
    F=nullspace(tuple(row+(0,)*n for row in NP)+
                tuple(a+scalevec(b,-1,p) for a,b in zip(V,U)),2*n,p)
    fixed=span_basis(tuple(v[:n] for v in F),n,p)
    # Global crossed cocycles with generator values u,v and the three
    # defining relations P^r=Q^s=1, [P,Q]=1.
    Z=nullspace(tuple(row+(0,)*n for row in NP)+
                tuple((0,)*n+row for row in NQ)+
                tuple(a+scalevec(b,-1,p) for a,b in zip(V,U)),2*n,p)
    BG=transpose(U+V)
    R=span_basis(tuple(v[:n] for v in Z),n,p)
    check(contains(Z,BG,2*n,p),"global coboundary not a cocycle")
    check(contains(K,fixed,n,p) and contains(fixed,R,n,p) and contains(R,B,n,p),
          "local class subspace nesting failed")
    return fixed,R,B,Z,BG,NP,NQ


def flattened_check(N,T,p,r,s,gdata):
    # Independent full inhomogeneous bar degree-one calculation.
    # Unknowns are arbitrary function values f(g), constrained by
    # f(gh)=f(g)+g f(h). Generator evaluations of every cocycle
    # and boundary must reproduce the above spaces bijectively.
    n=len(N)
    E=tuple(product(range(r),range(s)))
    idx={g:i for i,g in enumerate(E)}
    def times(g,h):
        return ((g[0]+h[0])%r,(g[1]+h[1])%s)
    P,Q=plus(eye(n),N,p),plus(eye(n),T,p)
    acts={g:mm(power(P,g[0],p),power(Q,g[1],p),p) for g in E}
    m=n*len(E)
    rows=[]
    for g in E:
        for h in E:
            i,j,k=(n*idx[x] for x in (g,h,times(g,h)))
            for a in range(n):
                row=[0]*m
                row[k+a]+=1
                row[i+a]-=1
                for b in range(n):
                    row[j+b]-=acts[g][a][b]
                rows.append(tuple(x%p for x in row))
    Z=nullspace(rows,m,p)
    B=transpose(tuple(row for g in E for row in minus(acts[g],eye(n),p)))
    check(contains(Z,B,m,p),"bar coboundary not a cocycle")
    def gen(vecs):
        i,j=(n*idx[g] for g in ((1,0),(0,1)))
        return tuple(v[i:i+n]+v[j:j+n] for v in vecs)
    for actual,expected in ((Z,gdata[3]),(B,gdata[4])):
        a,b=gen(actual),expected
        check(rank(a,2*n,p)==rank(actual,m,p)==rank(b,2*n,p) and
              contains(a,b,2*n,p),"bar generator evaluation disagrees")
    # Now compute local bar complex using the subset (i,0). No norm
    # equation in this computation. Compare its actual Q-fixed quotient
    # and actual restriction image, including all local function values.
    ids=tuple(n*idx[(i,0)]+j for i in range(r) for j in range(n))
    localrows=[]
    for i in range(r):
        for j in range(r):
            for a in range(n):
                row=[0]*(n*r)
                row[n*((i+j)%r)+a]+=1
                row[n*i+a]-=1
                for b in range(n):
                    row[n*j+b]-=acts[(i,0)][a][b]
                localrows.append(tuple(x%p for x in row))
    zloc=nullspace(localrows,n*r,p)
    bloc=transpose(tuple(row for i in range(r)
                         for row in minus(acts[(i,0)],eye(n),p)))
    restricted=tuple(tuple(v[j] for j in ids) for v in Z)
    check(contains(zloc,restricted,n*r,p) and contains(restricted,bloc,n*r,p),
          "bar restrictions do not lie in local cycles or contain boundaries")
    # Fixed preimage via Q action on each value on actual local cocycles.
    def defect(v):
        return tuple(a for i in range(0,n*r,n) for a in mv(T,v[i:i+n],p))
    fixed_dim=len(zloc)-rank(tuple(defect(v) for v in zloc)+bloc,n*r,p)+rank(bloc,n*r,p)
    check(fixed_dim==len(gdata[0]) and rank(restricted,n*r,p)==len(gdata[1])
          and rank(bloc,n*r,p)==rank(gdata[2],n,p),
          "bar fixed/restricted/boundary dimensions disagree")
    return len(rows)*m+len(localrows)*n*r


def verify(N,T,p,r,s,flatten=False,wrong=False):
    n=len(N)
    check(n>=1 and len(T)==n and is_p_power(r,p) and is_p_power(s,p),"bad fixture")
    check(power(N,r,p)==zero(n) and power(T,s,p)==zero(n),"generator power invalid")
    check(mm(N,T,p)==mm(T,N,p),"generators do not commute")
    data=generator_data(N,T,p,r,s)
    fixed,R,B,Z,BG,NP,NQ=data
    # Compute the actual defect from cocycles modulo true principal cocycles.
    dim_fixed=len(fixed)-rank(B,n,p)
    dim_res=len(R)-rank(B,n,p)
    actual=dim_fixed-dim_res
    dim_global=len(Z)-rank(BG,2*n,p)
    check(dim_global>=dim_res>=0 and actual>=0,"invalid H^1 quotient dimensions")
    # Independently compute the rank formula using powers of N,T.
    NP2,NQ2=power(N,r-1,p),power(T,s-1,p)
    check(NP==NP2 and NQ==NQ2,"norm differs from nilpotent power")
    K,L=nullspace(NP2,n,p),nullspace(NQ2,n,p)
    TK,NL,NM=image(T,K,p),image(N,L,p),transpose(N)
    lower=inter_dim(TK,NL,n,p)
    upper=inter_dim(TK,NM,n,p)
    D=upper-(rank(NL,n,p) if wrong else lower)
    check(actual==D,"actual cokernel dimension differs from intersection formula")
    t_rank=rank(NQ2,n,p)
    check(D<=t_rank<=n//s,"generic defect bound failed")
    if r==s==2:
        check(D<=t_rank//2<=n//4,"square-zero pair bound failed")
    else:
        kerN_in_L=contains(L,nullspace(N,n,p),n,p)
        NM_in_sum=contains(TK+NL,NM,n,p)
        saturated=t_rank==n//s
        check((D==t_rank)==(kerN_in_L and NM_in_sum),"rank-bound equality criterion failed")
        check((D==n//s)==(kerN_in_L and NM_in_sum and saturated),"floor-bound equality criterion failed")
    entries=flattened_check(N,T,p,r,s,data) if flatten else 0
    return (dim_global,dim_fixed,dim_res,D,upper,lower,rank(NL,n,p)),entries


def jordan(n):
    return tuple(tuple(int(j==i+1) for j in range(n)) for i in range(n))


def block(*blocks):
    total=sum(map(len,blocks)); at=0; result=[]
    for B in blocks:
        result.extend((0,)*at+row+(0,)*(total-at-len(B)) for row in B)
        at+=len(B)
    return tuple(result)


def square_zero_obstruction():
    N=((0,1,0,0),(0,0,0,0),(0,0,0,0),(0,0,0,0))
    T=((0,0,0,1),(0,0,0,0),(0,1,0,0),(0,0,0,0))
    return N,T


def rectangle(a,b):
    cells=tuple(product(range(a),range(b)))
    N=tuple(tuple(int(i+1==u and j==v) for u,v in cells) for i,j in cells)
    T=tuple(tuple(int(i==u and j+1==v) for u,v in cells) for i,j in cells)
    return N,T


def cases():
    N,T=square_zero_obstruction()
    yield 'regular square-zero obstruction',N,T,2,2,2,True,1
    for k in (2,3,4):
        yield f'square-zero {k} blocks',block(*([N]*k)),block(*([T]*k)),2,2,2,False,k
    for p,r,s in ((3,3,3),(2,2,4),(2,4,4),(3,9,3),(5,5,5),(3,3,9),(2,2,8)):
        T=jordan(s); N=power(T,s-1,p)
        yield f'single {s}-chain r={r} p={p}',N,T,p,r,s,r*s<=9,1
        yield f'two {s}-chains r={r} p={p}',block(N,N),block(T,T),p,r,s,False,2
        yield f'{s}-chain with trivial summand',block(N,zero(1)),block(T,zero(1)),p,r,s,False,1
    N=jordan(2)
    yield 'r>2, s=2',N,N,2,4,2,True,1
    yield 'r>2, s=2, two blocks',block(N,N),block(N,N),2,4,2,False,2
    yield 'raw denominator not contained',N,zero(2),2,2,2,True,0
    yield 'swap coefficient with trivial P',zero(2),N,2,2,2,True,0
    N,T=rectangle(2,2)
    yield 'rectangle, nonzero NT and denominator',N,T,2,2,2,True,0
    N=jordan(3)
    yield 'shared chain, nonzero denominator',N,N,3,3,3,True,0


def exhaustive():
    # Exhaust ALL square-zero matrices and ALL commuting pairs in these
    # dimensions, not only upper triangular matrices.
    for n,p in ((1,2),(2,2),(3,2),(2,3)):
        S=[]
        for xs in product(range(p),repeat=n*n):
            A=tuple(xs[i*n:(i+1)*n] for i in range(n))
            if mm(A,A,p)==zero(n):
                S.append(A)
        for N in S:
            for T in S:
                if mm(N,T,p)==mm(T,N,p):
                    yield N,T,p,p,p
                    if p==2:
                        yield N,T,p,4,2
                        yield N,T,p,2,4
                        yield N,T,p,4,4


def seeded():
    # Commuting nilpotents in nontrivial block/tensor families.
    # Generate random strictly upper-triangular matrices, then use
    # commuting polynomials. Keep only valid generator orders.
    rng=random.Random(314)
    for p,r,s in ((2,2,2),(2,2,4),(2,4,2),(2,4,4),(3,3,3),(5,5,5)):
        for _ in range(35):
            n=rng.randint(1,9)
            J=tuple(tuple(rng.randrange(p) if i<j else 0 for j in range(n)) for i in range(n))
            polys=[]
            for k in (r,s):
                A=zero(n)
                for j in range(1,n):
                    a=rng.randrange(p)
                    A=plus(A,tuple(scalevec(row,a,p) for row in power(J,j,p)),p)
                if power(A,k,p)!=zero(n):
                    A=power(A,n//k+1,p)
                polys.append(A)
            yield *polys,p,r,s
        # Independent shift operators on rectangular arrays, then
        # commuting polynomial combinations with admissible exponents.
        for _ in range(15):
            a,b=rng.randint(1,min(r,4)),rng.randint(1,min(s,4))
            X,Y=rectangle(a,b); n=a*b
            polys=[]
            for k in (r,s):
                A=zero(n)
                for i,j in product(range(a),range(b)):
                    if not (i or j):
                        continue
                    B=mm(power(X,i,p),power(Y,j,p),p)
                    c=rng.randrange(p)
                    A=plus(A,tuple(scalevec(row,c,p) for row in B),p)
                if power(A,k,p)!=zero(n):
                    A=power(A,n//k+1,p)
                polys.append(A)
            yield *polys,p,r,s


def fixed_T_spectrum():
    # Keep T literally unchanged throughout each sweep. Activate full
    # Jordan chains one at a time (pairs in the square-zero exception).
    for p,r,s,full in ((2,2,2,5),(2,2,2,6),(2,4,2,5),
                       (2,2,4,3),(3,3,3,4),(5,5,5,3),(2,2,8,2)):
        tails=(zero(1),jordan(s-1))
        T=block(*([jordan(s)]*full+list(tails)))
        rankT=rank(power(T,s-1,p),len(T),p)
        cap=rankT//2 if r==s==2 else rankT
        seen=[]
        for k in range(cap+1):
            if r==s==2:
                # Relative to T=J2+J2, N sends e2 to e3.
                active=((0,0,0,0),(0,0,0,0),(0,1,0,0),(0,0,0,0))
                N=block(*([active]*k+[zero(2)]*(full-2*k)+[zero(1),zero(s-1)]))
            else:
                active=power(jordan(s),s-1,p)
                N=block(*([active]*k+[zero(s)]*(full-k)+[zero(1),zero(s-1)]))
            result,_=verify(N,T,p,r,s)
            check(result[3]==k,"fixed-T construction misses requested defect")
            seen.append(result[3])
        check(seen==list(range(cap+1)),"wrong constructed fixed-T range")
        yield p,r,s,len(T),rankT,seen


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-fixture',action='store_true')
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            verify(jordan(2),zero(2),2,2,2,wrong=True)
            print("ERROR: negative fixture unexpectedly passed")
            return 2
        entries=count=0
        for name,N,T,p,r,s,flat,want in cases():
            result,k=verify(N,T,p,r,s,flat)
            h,f,i,D,a,b,nl=result
            check(D==want,f"wrong expected defect at {name}")
            if name=='raw denominator not contained':
                check(nl>b and a==b==0,"fixture fails to expose raw denominator")
            print(f"{name}, n={len(N)}, char={p}, orders=({r},{s}): H1={h}, fixed={f}, image={i}, D={D}, numerator={a}, denominator={b}, rank(NL)={nl}")
            count+=1;entries+=k
        for name,family in (('exhaustive',exhaustive()),('seeded',seeded())):
            ct=pos=eq=0
            for N,T,p,r,s in family:
                result,k=verify(N,T,p,r,s)
                D=result[3]; ct+=1;pos+=D>0;eq+=D==len(N)//(4 if r==s==2 else s)
            print(f'{name}: {ct} pairs/orders, {pos} positive defects, {eq} bound equalities')
            count+=ct
        for p,r,s,n,rankT,seen in fixed_T_spectrum():
            count+=len(seen)
            print(f'fixed T: char={p}, orders=({r},{s}), n={n}, rank(T^(s-1))={rankT}, attained={seen}')
        print(f"PASS: {count} finite cases; full bar-cocycle matrix entries {entries}")
        print("Finite checks only; not a theorem for arbitrary dimension.")
    except ValueError as e:
        print(f"FAIL: {e}")
        return 1
    return 0


if __name__=='__main__':
    raise SystemExit(main())
