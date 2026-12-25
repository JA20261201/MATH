#!/usr/bin/env python3
"""Exact supplementary controls for toral-core exterior and completion; stdlib only."""
from collections import Counter
from itertools import product

def sporadic(n):
    w = [[0]*n for _ in range(n)]
    if n==14:
        for i in range(7):
            for d,v in [(0,1),(1,1),(3,1),(-1,-1)]:
                j=7+(i+d)%7
                w[i][j]=w[j][i]=v
    else:
        assert n==16
        for i in range(n):
            for j in range(4):
                k=i^(1<<j)
                w[i][k]=(-1)**((i&((1<<j)-1)).bit_count())
    assert all(w[i][j]==w[j][i] for i in range(n) for j in range(n))
    assert all(sum(x*y for x,y in zip(w[i],w[j]))==4*(i==j)
               for i in range(n) for j in range(n))
    adj=[sum(1<<j for j,x in enumerate(row) if x) for row in w]
    assert all((adj[i]&adj[j]).bit_count()<=2 for i in range(n) for j in range(i))
    cases=Counter()
    for keep in range(1,(1<<n)-1):
        size=keep.bit_count()
        missing=(1<<n)-1-keep
        b=sum((a&missing).bit_count() for i,a in enumerate(adj) if keep>>i&1)
        assert b>=4 and not b%2
        if 4*size<=7*b:continue
        cols=[j for j in range(n) if missing>>j&1]
        assert len(cols)==1 or (len(cols)==2 and w[cols[0]][cols[1]]!=0)
        for j in cols:
            assert any(keep>>i&1 and adj[i]&missing==1<<j for i in range(n))
        cases[len(cols),b]+=1
    print(f"S{n}: proper subsets={(1<<n)-2}, exceptions={sorted(cases.items())}")

    return w

def toral():
    count=0; good=0
    for k in range(5,11):
        for s in product(range(3), repeat=k):
            count+=1
            if not any(s):continue
            if any(all(s[(j+t)%k]==2 for t in range(4)) for j in range(k)):continue
            b=sum(2*(v+s[(j+1)%k]-v*s[(j+1)%k]) for j,v in enumerate(s))
            assert 4*sum(s)<=7*b
            good+=1
    print(f"Toral k=5..10: occupancy words={count}, retained tests={good}")
def triangular(w):
    from sympy import Matrix, ZZ, eye, zeros
    from sympy.matrices.normalforms import smith_normal_form
    from itertools import combinations
    import random
    n=len(w); W=Matrix(w); H=2*eye(n)+W; g=n//2
    def diagonal(C):
        return tuple(abs(int(z)) for z in smith_normal_form(C,domain=ZZ).diagonal())
    def high(d,m):return sum(v%(1<<m)==0 for v in d)
    assert sum(z==0 for z in diagonal(H))==g
    candidates=[(j,) for j in range(n)]+[t for t in combinations(range(n),2) if w[t[0]][t[1]]]
    rng=random.Random(7302+n); tests=0; strict=0
    for J in candidates:
        E=eye(n)[:,list(J)]; rows=[]
        for j in J:
            i=next(i for i in range(n) if i not in J and w[i][j] and sum(bool(w[i][l]) for l in J)==1)
            rows.append((-w[i][j]*(2*eye(n)-W)[:,i]).T)
        D=Matrix.vstack(*rows)
        assert D*E==eye(len(J)) and D*H==zeros(len(J),n)
        bsize=rng.randrange(1,4)
        B=Matrix(bsize,bsize,[rng.choice([0,0,0,4,8,16,32,-1]) for _ in range(bsize*bsize)])
        T=Matrix(len(J),bsize,[rng.choice([-2,-1,1,2]) for _ in range(len(J)*bsize)])
        C=H.row_join(E*T).col_join(zeros(bsize,n).row_join(B))
        ds,db=diagonal(C),diagonal(B)
        assert ds.count(0)<=g+db.count(0)
        for m in range(3,8):
            assert high(ds,m)<=g+high(db,m)
            strict+=high(ds,m)<g+high(db,m);tests+=1
        assert sum((x*y) for x,y in zip(C-4*eye(n+bsize),C-4*eye(n+bsize)))==16*g+sum(x*x for x in T)+sum(x*x for x in B-4*eye(bsize))
    print(f"S{n}: primitive free targets and triangular Smith, cases={len(candidates)}, high comparisons={tests}, strict={strict}")

if __name__=='__main__':
    triangular(sporadic(14));triangular(sporadic(16));toral()
