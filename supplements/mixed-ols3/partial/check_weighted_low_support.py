#!/usr/bin/env python3
"""Exhaustively classify three weighted-contact subtypes at d=2,Q=4.
Restricted growth strings index vertex relabelings; sign gauge retains all chords.
Smith generator count modulo 8 is an exact necessary condition for a rank-six lift.
Then independently enumerate ternary OA paths up to codeword/pair transitivity.
Python 3 stdlib. No network, models or numeric rank tolerance.
"""
from itertools import combinations, permutations, product
from collections import Counter

def pop(x):return bin(x).count('1')

def rank2(rows):
    base={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i not in base:base[i]=r;break
            r^=base[i]
    return len(base)

def smith_count(M):
    A=[[x&7 for x in row] for row in M]
    q=8;n=len(A);k=0
    while k<n and q>1:
        pivot=next(((i,j) for i in range(k,n) for j in range(k,n)
                    if A[i][j]&1),None)
        if pivot is None:
            q//=2
            for i in range(k,n):
                for j in range(k,n): A[i][j]//=2
            continue
        i,j=pivot;A[k],A[i]=A[i],A[k]
        for row in A:row[k],row[j]=row[j],row[k]
        u=A[k][k]   # each odd is its own inverse mod 2, 4, and 8
        for i in range(k+1,n):
            c=A[i][k]*u
            for j in range(k+1,n):A[i][j]=(A[i][j]-c*A[k][j])&(q-1)
        k+=1
    return k

def rgstrings(n):
    def rec(xs=(),m=-1):
        if len(xs)==n:yield xs;return
        for i in range(min(m+2,9)):yield from rec(xs+(i,),max(m,i))
    yield from rec()

def viable_types(mags):
    """All absolute-weight patterns, forest ±1 sign gauge, mod-8 Smith screen."""
    E=len(mags);alltypes=filtered=0;survivors=[]
    for xs in rgstrings(2*E):
        edges=[(xs[2*i],xs[2*i+1],z) for i,z in enumerate(mags)]
        if len({(a,b) for a,b,z in edges})!=E:continue
        alltypes+=1;n=1+max(xs)
        O={a for a,b,z in edges}&{b for a,b,z in edges};h=len(O)
        if not 3<=h<=sum(mags)-3:continue
        rows=[0]*n
        for a,b,z in edges:
            if z%2 and a in O and b in O:rows[a]|=1<<b
        if rank2(rows)>h-3:continue
        filtered+=1
        pa=list(range(n));free=[]
        def root(x):
            while pa[x]!=x:x=pa[x]
            return x
        for i,(a,b,z) in enumerate(edges):
            x,y=root(a),root(b)
            if x==y:free.append(i)
            else:pa[x]=y
        signed=[]
        for signs in product((1,-1),repeat=len(free)):
            ss=dict(zip(free,signs))
            G=[(a,b,z*ss.get(i,1)) for i,(a,b,z) in enumerate(edges)]
            M=[[2*int(i==j) for j in range(9)] for i in range(9)]
            for a,b,z in G:M[a][b]+=z
            if smith_count(M)<=6:signed.append(G)
        if signed:survivors.append(signed)
    return alltypes,filtered,survivors

def shape(signed,w,k):
    units=[(a,b) for a,b,z in signed if abs(z)==1]
    doubles=[(a,b,z) for a,b,z in signed if abs(z)==2]
    assert len(units)==w and len(doubles)==k
    assert all(a==b and z==-2 for a,b,z in doubles)
    labels={a for a,b,z in doubles}
    assert not any(a in labels or b in labels for a,b in units)
    U=[a for a,b in units];V=[b for a,b in units]
    O=set(U)&set(V)
    assert len(set(U))==w and len(set(V))==w and len(O)==w//2
    assert all((a in O)!=(b in O) for a,b in units)

def classify():
    for (w,k,expected) in [(2,2,(3075,12,2)),(4,1,(80977,144,12)),(3,2,(80977,1116,66))]:
        alltypes,filtered,ss=viable_types([1]*w+[2]*k)
        assert (alltypes,filtered,len(ss))==expected
        for signed_list in ss:
            for signed in signed_list:
                assert all(a==b for a,b,z in signed if abs(z)==2)
                if w in (2,4):shape(signed,w,k)
        print(f"{w} unit, {k} double: {alltypes} positional types, {filtered} contact candidates, {len(ss)} surviving position types")
        if w==3:print("E=11 forced both doubles diagonal; not excluded")

CELLS=list(product(range(3),repeat=4))
CODE=[(i,j,(i+j)%3,(2*i+j)%3) for i,j in product(range(3),repeat=2)]
CUTS=[(0,1,2,3),(0,2,1,3),(0,3,1,2)]
MAPS=[[(next(i for i,v in enumerate(CODE) if v[a]==w[a] and v[b]==w[b]),
        next(i for i,v in enumerate(CODE) if v[c]==w[c] and v[d]==w[d]))
       for w in CELLS] for a,b,c,d in CUTS]
INV=[{uv:k for k,uv in enumerate(allpairs)} for allpairs in MAPS]
assert all(len(z)==81 for z in INV)
def paths(s,cut,deleted):
    u=[MAPS[cut][i][0] for i in s];v=[MAPS[cut][i][1] for i in s];w=len(s)
    O=set(u)&set(v)
    return (len(set(u))==len(set(v))==w and len(O)==w//2
            and not set(deleted)&(set(u)|set(v))
            and all((a in O)!=(b in O) for a,b in zip(u,v)))

def enumer(w,deleted):
    free=set(range(9))-set(deleted);k=w//2
    seen=set();pass2=pass3=0
    for O in combinations(sorted(free),k):
        for S in permutations(sorted(free-set(O)),k):
            for U in permutations(sorted(free-set(O)-set(S)),k):
                cells=tuple(sorted([INV[0][s,o] for s,o in zip(S,O)]+
                                   [INV[0][o,u] for o,u in zip(O,U)]))
                assert cells not in seen # ordered middle fixes each unique 2-path decomposition
                seen.add(cells)
                assert paths(cells,0,deleted)
                if not paths(cells,1,deleted):continue
                pass2+=1
                if not paths(cells,2,deleted):continue
                pass3+=1
    assert pass3==0
    print(f"{w} units, fixed deleted labels {deleted}: {len(seen)} first-cut path sets, {pass2} after cut 2, {pass3} after cut 3")

if __name__=='__main__':
    classify()
    enumer(2,(0,1))
    enumer(4,(0,))

