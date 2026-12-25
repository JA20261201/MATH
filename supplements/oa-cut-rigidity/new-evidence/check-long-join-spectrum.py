"""Check actual cuts, all-walk pruning and prime-local rank transfer.
No third-party dependencies. Finite checks, not a proof of the theorem."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random

def dist(x,y): return sum(a!=b for a,b in zip(x,y))

def proj(x,I): return tuple(x[i] for i in I)

def splice(x,y,I): return tuple(x[i] if i in I else y[i] for i in range(len(x)))

def alpha(k):
    t0=k//2+2 if k%2==0 else (k+1)//2+1
    # ceil((k+1)/2)+1
    assert t0==(k+2)//2+1
    L=comb(2*k,k)
    return min(Fraction(1),Fraction(max(comb(2*k-t0,(2*k-t0)//2),2**k),L))

def rank(A):
    A=[list(map(Fraction,row)) for row in A]
    m=len(A); n=len(A[0]) if A else 0
    i=0
    for j in range(n):
        z=next((z for z in range(i,m) if A[z][j]),None)
        if z is None: continue
        A[i],A[z]=A[z],A[i]
        pivot=A[i][j]
        for z in range(i+1,m):
            if A[z][j]:
                v=A[z][j]/pivot
                for w in range(j,n): A[z][w]-=v*A[i][w]
        i+=1
        if i==m:break
    return i

def val(n,p):
    if not n:return 10**6
    n=abs(n); k=0
    while n%p==0:n//=p;k+=1
    return k

def vfrac(x,p):
    if not x:return 10**6
    return val(x.numerator,p)-val(x.denominator,p)

def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]

def identity(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def audit(C,R,d,Q,p,e,rng,matrix_test=True):
    C=tuple(C); n=len(C); k=len(C[0])//2
    assert all(dist(a,b)>=k+1 for a,b in combinations(C,2))
    assert p**e>=2*d and val(d*Q,p)>3*(e-1)
    On=[(i,R.get(c,0)) for i,c in enumerate(C)]
    Off={x:v for x,v in R.items() if x not in C and v}
    N=len(Off); a=sum((d+r)%p**e==0 for _,r in On)
    Eon=sum(r*r for _,r in On); Eoff=sum(r*r for r in Off.values())
    assert a*d*d<=Eon
    t0=(k+2)//2+1; L=comb(2*k,k); coeff=alpha(k)
    joins=Counter(); actual=Counter(); costs=[]
    total_removed=backtrack=0; sample=None
    ell=(k+2)//2; gamma=Fraction(k,2*(2*k-1))
    near={}
    cluster=Counter()
    for x in Off:
        close=[i for i,c in enumerate(C) if dist(x,c)<ell]
        assert len(close)<=1
        if close:
            near[x]=close[0];cluster[close[0]]+=1
    centercount=Counter(); mid_sample=None
    for I_tuple in combinations(range(2*k),k):
        I=set(I_tuple); J=tuple(i for i in range(2*k) if i not in I)
        left={proj(c,I_tuple):i for i,c in enumerate(C)}
        right={proj(c,J):i for i,c in enumerate(C)}
        assert len(left)==len(right)==n
        edges={}
        for x in Off:
            u=left.get(proj(x,I_tuple));v=right.get(proj(x,J))
            if u is not None and v is not None:
                assert u!=v
                edges[x]=(u,v)
        for x,y in product(Off,repeat=2):
            if dist(x,y)>=t0 and splice(y,x,I) in C:joins[x,y]+=1
        pairs={(x,y) for x,y in product(edges,repeat=2)
               if edges[x][1]==edges[y][0] and dist(x,y)>=t0}
        b=len(pairs);costs.append(b);actual.update(pairs)
        backtrack+=sum(edges[x]==edges[y][::-1] for x,y in pairs)
        drop={y for x,y in pairs}
        assert len(drop)<=b
        total_removed+=len(drop)
        keep={edges[x] for x in edges if x not in drop}
        assert not any(v==z[0] for u,v in keep for w in keep if w[1]==u for z in keep), 'three-walk survived'
        mixed={u for u,v in keep}&{v for u,v in keep}
        for c in mixed:
            inc=[x for x,(u,v) in edges.items() if x not in drop and v==c]
            out=[x for x,(u,v) in edges.items() if x not in drop and u==c]
            assert inc and out
            assert all(near.get(x)==c for x in inc+out)
            chosen={next(i for i in range(2*k) if C[c][i]!=x[i]) for x in near if near[x]==c}
            assert chosen & I and chosen-set(I)
        centercount.update(mixed)
        newkeep={(u,v) for u,v in keep if u not in mixed and v not in mixed}
        assert not ({u for u,v in newkeep}&{v for u,v in newkeep})
        if mid_sample is None or b+len(mixed)<mid_sample[0]:
            mid_sample=b+len(mixed),edges,drop,mixed

        if sample is None or b<sample[0]:
            sample=b,edges,drop
    assert all(v<=coeff*L for v in joins.values())
    assert all(v<=joins[pair] for pair,v in actual.items())
    assert min(costs)<=coeff*N*(N-1)
    assert all(v<=gamma*cluster[c]*L for c,v in centercount.items())
    mid_cost,_,_,_=mid_sample
    assert mid_cost<=coeff*N*(N-1)+gamma*N

    if matrix_test:
        b,edges,drop=sample
        retained=[i for i in range(n) if (d+On[i][1])%p**e]
        m=len(retained)
        pos={i:j for j,i in enumerate(retained)}
        D=[d+On[i][1] for i in retained]
        U=[[0]*m for _ in range(m)]
        for x,(u,v) in edges.items():
            if x not in drop and u in pos and v in pos:
                U[pos[u]][pos[v]]=Off[x]
        Hinv=[[Fraction(1,D[i]) if i==j else Fraction(0) for j in range(m)] for i in range(m)]
        H=[[D[i] if i==j else 0 for j in range(m)] for i in range(m)]
        HU=matmul(Hinv,U); HU2=matmul(HU,HU);HU3=matmul(HU2,HU)
        assert all(z==0 for row in HU3 for z in row)
        P=matmul([[int(i==j)-HU[i][j]+HU2[i][j] for j in range(m)] for i in range(m)],Hinv)
        assert matmul([[H[i][j]+U[i][j] for j in range(m)] for i in range(m)],P)==identity(m)
        assert all(vfrac(d*Q*z,p)>=1 for row in P for z in row)
        K=[[rng.randint(-5,5) for j in range(n)] for i in range(n)]
        S=[[int(i==j)*(d+On[i][1])+d*Q*K[i][j] for j in range(n)] for i in range(n)]
        for x,(u,v) in edges.items():S[u][v]+=Off[x]
        rk=rank(S)
        assert n-rk<=a+min(N,b)
        assert n-rk<=a+min(N,coeff*N*(N-1))
        E=Eon+Eoff
        assert n-rk<=max(Fraction(E,d*d),coeff*E*(E-1))
        # The weaker modulus, exactly at one step beyond 2(e-1).
        Qmid=p**max(0,2*(e-1)+1-val(d,p))
        assert val(d*Qmid,p)>2*(e-1)
        cost,edges,drop,mixed=mid_sample
        S=[[int(i==j)*(d+On[i][1])+d*Qmid*K[i][j] for j in range(n)] for i in range(n)]
        for x,(u,v) in edges.items():S[u][v]+=Off[x]
        rk=rank(S)
        assert n-rk<=a+min(N,cost)
        assert n-rk<=a+min(N,coeff*N*(N-1)+gamma*N)
        assert n-rk<=max(Fraction(E,d*d),gamma*E+coeff*E*(E-1))
    return L, len(joins),sum(actual.values()),total_removed,backtrack,sum(centercount.values())

def family(h,k,rng):
    n=2*k
    C=[tuple(rng.randrange(h) for i in range(n))]
    for _ in range(500):
        v=tuple(rng.randrange(h) for i in range(n))
        if all(dist(v,c)>=k+1 for c in C):C.append(v)
        if len(C)==8: break
    return C

def extended_rs(p,k):
    return [tuple(sum(c[j]*pow(i,j,p) for j in range(k))%p for i in range(2*k-1))+(c[-1],)
            for c in product(range(p),repeat=k)]

def make_R(C,h,d,rng):
    n=len(C[0]);k=n//2
    R={c:rng.choice([0,0,0,-d,d,-1,1,2*d,-2*d]) for c in C}
    # Plant a complementary pair of off-cells (two-cycle) and add independent splices.
    I=set(range(0,n,2)); u,v=C[:2]
    x,y=splice(u,v,I),splice(v,u,I)
    assert x not in C and y not in C and x!=y
    R[x]=1;R[y]=-1
    for _ in range(10):
        a,b=rng.sample(C,2); I=set(rng.sample(range(n),k))
        x=splice(a,b,I)
        if x not in C:R[x]=rng.choice([-2,-1,1,2])
    for _ in range(4):
        x=tuple(rng.randrange(h) for i in range(n))
        if x not in C:R[x]=rng.choice([-2,-1,1,2])
    return R

if __name__=='__main__':
    rng=Random(252564)
    totals=[0]*6; cases=matrices=0
    choices=[(2,8,2,2),(3,27,3,2),(4,32,2,3),(6,512,2,4),(6,729,3,3),(5,-125,5,2)]
    for k in (2,3,4,5,6):
        for h in (3,4,5,7):
            for d,Q,p,e in choices:
                C=family(h,k,rng)
                if len(C)<2:continue
                R=make_R(C,h,d,rng)
                rows=audit(C,R,d,Q,p,e,rng)
                totals=[x+y for x,y in zip(totals,rows)]
                cases+=1;matrices+=1
    for h,k in [(3,2),(5,3)]:
        C=extended_rs(h,k);d,Q,p,e=choices[0];R=make_R(C,h,d,rng)
        # Actual complete arrays: check joins and all three-edge walks only,
        # avoid dense 125-by-125 Fraction elimination.
        rows=audit(C,R,d,Q,p,e,rng,matrix_test=False)
        totals=[x+y for x,y in zip(totals,rows)]
        cases+=1
    L,pairs,bad,removed,backtrack,mixed=totals
    assert backtrack>0 and removed>0
    print(f'PASS: {cases} code/residual cases (including 2 complete arrays), {L} balanced cuts; {pairs} distinct pair/code cases with actual joins.')
    print(f'{bad} bad ordered adjacency incidences, including {backtrack} reverse-edge incidences; {removed} entries pruned. Every remaining graph is free of directed length-three walks.')
    print(f'{matrices} independent exact rational inverse, p-local divisibility, and actual integral corrected-matrix rank checks.')

    print(f"{mixed} mixed-center incidences; unique short-center assignments and cut-averaged mixed-center bounds passed; {matrices} lower-precision exact rational rank checks.")

    # At minimal length k=2, a complete ternary array realizes each split
    # count exactly when residual cells change only their designated site.
    C=extended_rs(3,2); c=C[0]
    for sites,expected in [([0],0),([0,0],0),([0,1],4),([0,0,1],4),([0,1,2],6),([0,1,2,3],6)]:
        R={}
        used=Counter()
        for site in sites:
            used[site]+=1
            x=list(c);x[site]=(x[site]+used[site])%3;R[tuple(x)]=1
        res=audit(C,R,2,8,2,2,rng)
        assert res[-1]==expected and res[2]==0
    print("PASS: targeted actual full-array clusters m=1,2,3,4 including repeated chosen coordinates; mixed counts 0,0,4,4,6,6 on the 6 cuts.")
