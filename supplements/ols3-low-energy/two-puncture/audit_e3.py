"""Two-deletion E<=3 impossibility for every integer Q>=2.
Self-contained exact certificates; no external files or prior search output.
The combinatorial reduction and unit-block proof are in TWO-PUNCTURE-E3.md.
"""
from itertools import product, combinations
from collections import Counter

GRID=list(product(range(3),repeat=4))
CODE=[(a,b,(a+b)%3,(a+2*b)%3) for a,b in product(range(3),repeat=2)]
PUNCTURED=(GRID[31],GRID[62]);assert [CODE.index(x) for x in PUNCTURED]==[3,6]
TARGET={GRID.index(w):1 for w in CODE if w not in PUNCTURED}
def cut_pair(v,j):
    rows=(0,j);cols=tuple(i for i in range(4) if i not in rows)
    i,=tuple(i for i,w in enumerate(CODE) if all(v[k]==w[k] for k in rows))
    k,=tuple(i for i,w in enumerate(CODE) if all(v[k]==w[k] for k in cols))
    return i,k

allowed=[i for i,v in enumerate(GRID) if all(sum(x==y for x,y in zip(v,p))<=1 for p in PUNCTURED)]
assert len(allowed)==27
table=[[cut_pair(v,j) for v in GRID] for j in (1,2,3)]
surv=list(combinations(allowed,3))
counts=[len(surv)]
for c in table:
    surv=[s for s in surv if len({k for p in s for k in c[p]})==6]
    counts.append(len(surv))
assert surv==[(16,38,66),(23,51,73)]
print('Combinatorial census of all allowed supports:',counts,'; exact survivors:',surv)
def pencil(x,omitted):
    a=[[0]*81 for _ in range(54)]
    for pos,coefficient in x.items():
        v=GRID[pos];three=[v[j] for j in range(4) if j!=omitted]
        for slot in range(3):
            old=three[slot]
            for free in range(3):
                three[slot]=free;row=9*three[0]+3*three[1]+three[2]
                col=27*slot+9*free+3*v[omitted]+old
                if slot<2:a[27*slot+row][col]+=coefficient
                if slot>0:a[27*(slot-1)+row][col]-=coefficient
            three[slot]=old
    return a
def chart(A,L):
    """Maintain A and L under the very same unimodular integer transforms."""
    n=len(A);m=len(A[0]);records=[]
    i=0
    while i<min(n,m):
        hit=next(((r,c) for r in range(i,n) for c in range(i,m) if A[r][c] in (-1,1)),None)
        if hit is None:break
        r,c=hit;sign=A[r][c];records.append((r,c,sign))
        for M in [A,L]:
            M[i],M[r]=M[r],M[i]
            for a in M:a[i],a[c]=a[c],a[i]
            if sign==-1:M[i]=[-x for x in M[i]]
        for r in range(n):
            if i==r:continue
            a=A[r][i]
            if a:
                for M in [A,L]:M[r]=[x-a*y for x,y in zip(M[r],M[i])]
        for c in range(m):
            if i==c:continue
            a=A[i][c]
            if a:
                for M in [A,L]:
                    for row in M:row[c]-=a*row[i]
        i+=1
    return records
counts=Counter()
for s in surv:
    for signs in product((-1,1),repeat=3):
        A=pencil(dict(zip(s,signs)),1);L=pencil(TARGET,1)
        steps=chart(A,L);d=len(steps)
        assert d==24
        assert all(A[i][j]==int(i==j and i<d) for i in range(54) for j in range(81))
        D=[r[d:] for r in L[d:]]
        trail=chart(D,[[0]*57 for _ in range(30)])
        t=len(trail);assert t==10
        assert all(D[i][j]==int(i==j) for i in range(30) for j in range(57) if min(i,j)<t)
        counts[(d,t)]+=1
        print(s,signs,'constant-unit-pivots',d,'derivative-unit-pivots',t,'rank lower bound',d+t)
        # Emit exact pivot charts to permit a verifier with arbitrary row and
        # column permutations to reconstruct all 16 certificates.
        print('A pivots:',steps)
        print('D pivots:',trail)
assert counts=={(24,10):16}
print('PASS: for all 16 exact profiles, the displayed integral chart forces rank >=34>32 at EVERY integer Q>=2.')
