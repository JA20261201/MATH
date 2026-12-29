#!/usr/bin/env python3
"""Independent replay of the mathematical six-row certificate as actually printed.

Usage: python3 check_markdown.py /path/to/Q4-Exact.md
No author code or precomputed residue or pivot table used as a source.
"""
from ast import literal_eval
from itertools import combinations, product
from math import prod
from pathlib import Path
import re
import sys

def bareiss(M):
    a=[list(row) for row in M]; old=1; sign=1
    for k in range(len(a)-1):
        if not a[k][k]:
            p=next((p for p in range(k+1,len(a)) if a[p][k]),None)
            if p is None:return 0
            a[k],a[p]=a[p],a[k];sign=-sign
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                v=a[i][j]*a[k][k]-a[i][k]*a[k][j]
                assert v%old==0;a[i][j]=v//old
        old=a[k][k]
    return a[-1][-1]*sign
def component(f,site):
    return sum(prod(t[i][x] for i,x in enumerate(site)) for t in f)
def target(w):
    i,j,k,l=w
    return int(k==(i+j)%3 and l==(2*i+j)%3)
def main(src):
    factors=[tuple(literal_eval(a) for a in re.findall(r'\([\d,]+\)',l))
             for l in Path(src).read_text().splitlines() if re.match(r'\|[1-6]\|',l)]
    assert len(factors)==6 and all(len(f)==4 and all(len(v)==3 for v in f) for f in factors)
    words=list(product(range(3),repeat=4))
    r=[(component(factors,w)-2*target(w)+4)%8-4 for w in words]
    nz={i:c for i,c in enumerate(r) if c}
    print('residual from all 81 printed entries:',nz)
    assert nz=={0:-2,14:-1,43:1,47:-1,62:-1,76:-1}
    assert sum(c*c for c in r)==9
    for a,b in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))):
        def pivot(p):
            for idx in combinations(range(9),6):
                m=[[row[p[0]][j//3]*row[p[1]][j%3] for row in factors] for j in idx]
                d=bareiss(m)
                if d:return idx,d
            raise AssertionError('no nonzero six-minor')
        I,x=pivot(a);J,y=pivot(b)
        print('split',a,'rows',I,'cols',J,'det factorization',x,y,'product',x*y)
        if a==(0,1):assert x*y==-15590227968
    for u in (3,5,7,9,11,21,49,125,729,65537,3**17*5**3):
        eps=1 if u%4==1 else -1
        lifted=[]
        for f,(s,c) in zip(factors,list(nz.items())[::-1]):
            site=words[s];term=[]
            for i in range(4):
                v=[]
                for j in range(3):
                    # Signed coefficient placed on fourth axis; reverse term pairing.
                    a=f[i][j]*(eps if i==3 else 1)
                    b=int(site[i]==j)*(eps*c if i==3 else 1)
                    v.append(b+u*(((a-b)*pow(u,-1,8))%8))
                term.append(v)
            lifted.append(term)
        assert all((component(lifted,w)-2*u*target(w)-eps*c)%(8*u)==0 for w,c in zip(words,r))
    print('CRT: reverse pairings, all 81 entries at eleven odd multipliers including large prime powers/products')
if __name__=='__main__': main(sys.argv[1])
