#!/usr/bin/env python3
"""Independent star check. Python 3.8+, stdlib. No imports from the draft.

* Generate all labelled maps then remove relabellings by S_3 x S_3.
* Exhaust all 128 signs, and take orbits by all 512 vertex switchings.
* Compute every minor via integer Bareiss at base 65536. Since each signed
  coefficient has absolute value <= 7! < 32768 this is an injective
  polynomial encoding, not a numerical test of particular d or p.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
import csv, pathlib, sys

B = 1<<16
assert B>2*factorial(7)
def partitions(n):
    return sorted({min(tuple(p[x] for x in t) for p in permutations(range(3)))
                   for t in product(range(3),repeat=n)})

def cosets(edges):
    gauges = {sum((((m>>s)^(m>>t))&1)<<i for i,(s,t) in enumerate(edges))
              for m in range(512)}
    orbits = Counter(min(mask^g for g in gauges) for mask in range(128))
    assert sum(orbits.values())==128 and set(orbits.values())=={len(gauges)}
    return orbits

def det(A):
    # Fraction-free elimination on a fresh square minor.
    n=len(A)
    div=sgn=1
    for k in range(n-1):
        if not A[k][k]:
            swap=next((i for i in range(k+1,n) if A[i][k]),None)
            if swap is None: return 0
            A[k],A[swap]=A[swap],A[k]
            sgn=-sgn
        r=A[k]
        for i in range(k+1,n):
            v=A[i]
            for j in range(k+1,n):
                num=r[k]*v[j]-v[k]*r[j]
                assert num%div==0
                v[j]=num//div
        div=r[k]
    return sgn*A[-1][-1]

def order(a):
    # A zero encoding is a zero polynomial. For a nonzero encoding,
    # the number of trailing base-B zeroes is its exact x-adic order.
    assert a
    return ((a&-a).bit_length()-1)//16

def scan(A,k):
    subsets=list(combinations(range(9),k))
    best=mono=k+1
    wit=None
    for rows in subsets:
        for cols in subsets:
            z=det([[A[i][j] for j in cols] for i in rows])
            if z:
                v=order(z)
                best=min(best,v)
                if v<mono and abs(z)==B**v:
                    mono=v
                    wit=(rows,cols,1 if z>0 else -1)
    assert best<=k
    return best,mono,wit

def main():
    unsigned,weighted,counts = Counter(),Counter(),Counter()
    collected=[]
    for q in (1,2,3):
        for si in partitions(4-q):
            for so in partitions(3):
                m,n=len(set(si)),len(set(so))
                if m+n>5: continue
                unsigned[q]+=1
                arcs=[(0,j) for j in range(1,q+1)]
                arcs+=list(zip((4+t for t in si),(0,*range(q+1,4))))
                arcs+=list(zip((1,2,3),(4+m+t for t in so)))
                assert len(set(arcs))==7
                for signs,mult in cosets(arcs).items():
                    A=[[B*(i==j) for j in range(9)] for i in range(9)]
                    for k,(i,j) in enumerate(arcs):
                        A[i][j]=1-2*((signs>>k)&1)
                    u,_,_=scan(A,6)
                    w,v,(r,c,s)=scan(A,7)
                    assert w<=v<=u+2
                    counts[u,v]+=1
                    weighted[u,v]+=mult
                    collected.append((q,si,so,signs,mult,u,w,v,r,c,s))
    assert unsigned=={1:24,2:10,3:5}
    assert counts=={(0,2):7,(1,2):6,(1,3):14,(2,3):24,(2,4):2,(3,4):12}
    assert sum(weighted.values())==4992
    print("unsigned by q",dict(unsigned),"full signs",sum(weighted.values()))
    print("switching orbits",sum(counts.values()),"histogram",sorted(counts.items()))
    print("weighted by raw sign multiplicity",sorted(weighted.items()))
    print("minors checked",65*84**2,65*36**2)
    if len(sys.argv)>1:
        with pathlib.Path(sys.argv[1]).open("w",newline="") as f:
            w=csv.writer(f)
            w.writerow("q,source,sink,negative_mask,orbit_size,min6,min7,unit7,row7,col7,unit_sign".split(","))
            w.writerows(collected)
if __name__=="__main__":
    main()
