"""Exact splice count and finite obstruction checks; standard Python only."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
from fractions import Fraction

def dist(a,b): return sum(x!=y for x,y in zip(a,b))

def proj(w,I): return tuple(w[i] for i in I)

def verify(C,h,delta,check_all=True):
    C=set(C); m=len(C); k=len(next(iter(C)))//2; n=2*k
    assert m>=2 and all(dist(a,b)>=k+delta for a,b in combinations(C,2))
    cuts=list(combinations(range(n),k))
    IJs=[(I,tuple(i for i in range(n) if i not in I)) for I in cuts]
    counts=Counter()
    for I,J in IJs:
        rows={proj(c,I) for c in C}; cols={proj(c,J) for c in C}
        assert len(rows)==len(cols)==m
        raw=Counter()
        for u,v in product(C,repeat=2):
            x=tuple(u[i] if i in I else v[i] for i in range(n))
            raw[x]+=1
        assert len(raw)==m*m and max(raw.values())==1
        assert sum(c in C for c in raw)==m
        counts.update(raw)
    assert all(counts[c]==len(cuts) for c in C)
    assert sum(v for c,v in counts.items() if c not in C)==len(cuts)*m*(m-1)
    # Independently use the two projection supports, with no pair splicing.
    if check_all:
        tables=[(I,J,{proj(c,I) for c in C},{proj(c,J) for c in C}) for I,J in IJs]
        for x in product(range(h),repeat=n):
            expect=sum(proj(x,I) in R and proj(x,J) in T for I,J,R,T in tables)
            assert counts[x]==expect
    full=0; off_max=0
    for x,r in counts.items():
        if x in C: continue
        off_max=max(off_max,r)
        if r==len(cuts):
            B={c:{i for i in range(n) if c[i]!=x[i]} for c in C}
            Y=next((set(Y) for Y in combinations(range(n),k-1)
                    if all(not (b<=set(Y)) for b in B.values())),None)
            assert Y is not None
            endpoints=[]
            for i in set(range(n))-Y:
                ends=[c for c,b in B.items() if b<=Y|{i}]
                assert len(ends)==1
                v=ends[0]; assert i in B[v]
                endpoints.append(v)
            assert len(set(endpoints))==k+1
            assert all(len({v[i] for v in endpoints})==k+1 for i in Y)
            assert h>=k+1
            full+=1
    assert Fraction(off_max,len(cuts))>=Fraction(m*(m-1),h**n-m)
    return len(cuts), full

def extended_rs(p,k):
    assert p>=2*k-1
    return [tuple(sum(c[j]*pow(x,j,p) for j in range(k))%p for x in range(2*k-1))+(c[-1],)
            for c in product(range(p), repeat=k)]

if __name__=='__main__':
    rng=Random(252563)
    cases=cuts=full=0
    # Varied finite codes; include h<=k and minimal distance.
    for k in range(2,5):
        for h in (2,3,4):
            for delta in range(1,k+1):
                n=2*k
                a=tuple(rng.randrange(h) for _ in range(n)); b=list(a)
                for i in rng.sample(range(n),k+delta):
                    b[i]=(a[i]+rng.randrange(1,h))%h
                C=[a,tuple(b)]
                for _ in range(120):
                    v=tuple(rng.randrange(h) for i in range(n))
                    if all(dist(v,c)>=k+delta for c in C):C.append(v)
                x,y=verify(C,h,delta,check_all=h**n<=10000)
                cases+=1;cuts+=x;full+=y
    for h,k in [(3,2),(5,2),(5,3)]:
        C=extended_rs(h,k)
        x,y=verify(C,h,1,check_all=True)
        assert y==h**(2*k)-h**k
        print(f'EXTENDED_RS h={h} k={k}: full visibility for all {y} off-code words; mean = 1.')
        cases+=1;cuts+=x;full+=y
    print(f'PASS: {cases} finite codes, {cuts} oriented cuts; {full} fully visible off-code words had explicitly verified alphabet obstruction.')
