#!/usr/bin/env python3
"""Standalone exact support, pencil and unit elimination verifier; all integers."""
from itertools import product, combinations, permutations
from collections import Counter
G=tuple(product(range(3),repeat=4))
CODE=tuple((a,b,(a+b)%3,(a+2*b)%3) for a,b in product(range(3),repeat=2))
CUT=[]
for j in (1,2,3):
    P=((0,j),tuple(k for k in range(4) if k!=0 and k!=j))
    maps=[{tuple(w[k] for k in p):i for i,w in enumerate(CODE)} for p in P]
    CUT.append([tuple(M[tuple(z[k] for k in p)] for M,p in zip(maps,P)) for z in G])

# Full-target E4: generate all first-cut disjoint 4-arc supports.
ix={pair:i for i,pair in enumerate(CUT[0])}; assert len(ix)==81
counts=[0,0,0]
for I in combinations(range(9),4):
    for J in combinations([a for a in range(9) if a not in I],4):
        for perm in permutations(J):
            u=tuple(ix[i,j] for i,j in zip(I,perm)); counts[0]+=1
            if len({v for p in u for v in CUT[1][p]})<8: continue
            counts[1]+=1
            if len({v for p in u for v in CUT[2][p]})<8: continue
            counts[2]+=1
assert counts==[15120,450,0]
print('Full target E4: exact first-cut arcs and later survivors',counts)

def punctures(deleted):
    allowed=[i for i,z in enumerate(G) if all(sum(a==b for a,b in zip(z,G[p]))<=1 for p in deleted)]
    forbidden={CODE.index(G[p]) for p in deleted}
    U=list(combinations(allowed,3)); counts=[len(U)]
    for lab in CUT:
        V=[]
        for u in U:
            ends={k for p in u for k in lab[p]}
            if len(ends)==6 and not ends&forbidden:V.append(u)
        U=V; counts.append(len(U))
    return len(allowed),counts,U

def pencil(T,omit):
    others=[i for i in range(4) if i!=omit]; H=list(product(range(3),repeat=3)); M=[[0]*81 for _ in range(54)]
    for u,w in enumerate(H):
        for j in range(3):
            for o,k in product(range(3),repeat=2):
                z=[0]*4; z[omit]=o
                for l in range(3): z[others[l]]=k if l==j else w[l]
                c=27*j+9*w[j]+3*o+k
                val=T.get(27*z[0]+9*z[1]+3*z[2]+z[3],0)
                if j<2: M[27*j+u][c]+=val
                if j>0: M[27*(j-1)+u][c]-=val
    return M

def reduce_units(A,L=None,reverse=False):
    n,m=len(A),len(A[0]); d=0; piv=[]; mats=(A,) if L is None else (A,L)
    while d<min(n,m):
        hits=((i,j) for j in range(m-1,d-1,-1) for i in range(n-1,d-1,-1)) if reverse else ((i,j) for i in range(d,n) for j in range(d,m))
        hit=next(((i,j) for i,j in hits if abs(A[i][j])==1),None)
        if hit is None:break
        i,j=hit; sg=A[i][j]; piv.append((i,j,sg))
        for M in mats:
            M[d],M[i]=M[i],M[d]
            for r in M:r[d],r[j]=r[j],r[d]
            M[d]=[sg*x for x in M[d]]
        for i in range(n):
            if i==d:continue
            k=A[i][d]
            if k:
                for M in mats:M[i]=[x-k*y for x,y in zip(M[i],M[d])]
        for j in range(m):
            if j==d:continue
            k=A[d][j]
            if k:
                for M in mats:
                    for r in M:r[j]-=k*r[d]
        d+=1
    assert all(A[i][j]==int(i==j) for i in range(n) for j in range(m) if i<d or j<d)
    return d,piv

for deleted in ((0,),(0,62)):
    k=len(deleted); ar,counts,U=punctures(deleted)
    expected=(48,[17296,1248,192,8]) if k==1 else (27,[2925,96,10,2])
    assert (ar,counts)==expected
    expectedU=[(13,46,61),(16,38,66),(17,34,78),(22,39,59),(23,51,73),(26,32,65),(35,37,48),(58,69,74)] if k==1 else [(16,38,66),(23,51,73)]
    assert U==expectedU
    print('Deleted',deleted,'allowed',ar,'support census',counts,'supports',U)
    S={G.index(z):1 for z in CODE if G.index(z) not in deleted}
    for reverse in (False,True):
        hist=Counter(); target_h=18 if k==1 else 10
        for u in U:
            for sig in product((-1,1),repeat=3):
                cert=[]; all_counts=[]
                for o in range(4) if k==1 else (1,):
                    A=pencil(dict(zip(u,sig)),o); L=pencil(S,o)
                    d,p1=reduce_units(A,L,reverse)
                    assert d==24 and all(A[i][j]==int(i==j and i<24) for i in range(54) for j in range(81))
                    D=[r[d:] for r in L[d:]]
                    h,p2=reduce_units(D,reverse=reverse);all_counts.append(h)
                    if h>=target_h: cert.append((o,h,p1,p2))
                assert len(cert)==1 and cert[0][1]==target_h
                o,h,p1,p2=cert[0];hist[o]+=1
                if k==1:assert sorted(all_counts)==[13,13,13,18]
                print('reverse',reverse,'support',u,'signs',sig,'derivatives',all_counts,'omitted',o)
                print('constant pivots',p1,'derivative pivots',p2)
        assert hist==({0:16,1:16,2:16,3:16} if k==1 else {1:16})
        print('PASS deleted',deleted,'reverse',reverse,'histogram',dict(sorted(hist.items())),'rank lower bound',24+target_h)
print('PASS all three lower bounds for every integer Q>=2.')
