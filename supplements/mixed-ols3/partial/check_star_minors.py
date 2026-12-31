#!/usr/bin/env python3
"""65-type exact certificates for the seven-contact, four-overlap, loopless case.
No imports other than stdlib. Polynomials are integer coefficient vectors in x.
Prints full edge lists, witness minor row/column sets and exponents with --certs.
Each input minor uses a recursive signed matching expansion, not numeric evaluation.
"""
from itertools import combinations, product
from collections import Counter,defaultdict
import sys

def partitions(n):
    """Restricted growth strings: all set partitions, in order of first appearance."""
    def gen(xs=(),m=-1):
        if len(xs)==n: yield xs;return
        for j in range(m+2): yield from gen(xs+(j,),max(j,m))
    yield from gen()

def types():
    for q in range(1,4):  # center 0, J={1,...,q}; assume no loop
        needs_in=(0,)+tuple(range(q+1,4))
        for pin in partitions(4-q):
            for pout in partitions(3):
                ns,nt=max(pin)+1,max(pout)+1
                if ns+nt>5: continue
                edges=[(0,i) for i in range(1,q+1)]
                edges += [(4+u,v) for u,v in zip(pin,needs_in)]
                edges += [(u,4+ns+v) for u,v in zip(range(1,4),pout)]
                assert len(edges)==len(set(edges))==7
                parent=list(range(9)); chords=[]
                def root(x):
                    while parent[x]!=x: x=parent[x]
                    return x
                for i,(s,t) in enumerate(edges):
                    x,y=root(s),root(t)
                    if x==y:chords.append(i)
                    else:parent[x]=y
                # Diagonal ±1 gauge normalizes every edge of a forest to +1.
                for signs in product((1,-1),repeat=len(chords)):
                    sgn=dict(zip(chords,signs))
                    yield q,pin,pout,[(u,v,sgn.get(i,1)) for i,(u,v) in enumerate(edges)]
def minor_book(E,k):
    """Map nonzero det polynomial, up to sign, to one row / column witness.
    A selected offdiagonal entry contributes ±1, a diagonal contributes x."""
    opts=[[(u,1,1)] for u in range(9)]
    for u,v,sgn in E:
        assert u!=v
        opts[u].append((v,0,sgn))
    book={}
    for rows in combinations(range(9),k):
        poly=defaultdict(lambda:[0]*(k+1))
        def visit(i,used,deg,z):
            if i==k:
                poly[used][deg]+=z;return
            for c,step,v in opts[rows[i]]:
                if (used>>c)&1:continue
                # Append c to a partial permutation: count earlier columns > c.
                neg=bin(used>>(c+1)).count('1')%2
                visit(i+1,used|(1<<c),deg+step,-z*v if neg else z*v)
        visit(0,0,0,1)
        for mask,p in poly.items():
            if not any(p):continue
            if next(v for v in p if v)<0:p=[-v for v in p]
            book.setdefault(tuple(p),(rows,tuple(i for i in range(9) if mask>>i&1)))
    return book
def first(p):return next(i for i,v in enumerate(p) if v)
def main():
    counts=Counter()
    for idx,(q,pi,po,edges) in enumerate(types(),1):
        six=minor_book(edges,6);seven=minor_book(edges,7)
        u=min(map(first,six))
        one=[m for m in seven if sum(v!=0 for v in m)==1 and m[first(m)]==1]
        m=min(one,key=first)
        v=first(m)
        assert v<=u+2,(edges,u,v)
        counts[u,v]+=1
        if '--certs' in sys.argv:
            print(f'{idx:02d} q={q} pin={pi} pout={po}; E={edges}; all 6-minors divisible by x^{u}; 7-minor {seven[m]} = ±x^{v}')
    assert counts=={(3,4):12,(2,3):24,(1,3):14,(1,2):6,(0,2):7,(2,4):2}
    print('All 65 signed types passed. (u,v): count =',sorted(counts.items()))
if __name__=='__main__':main()

