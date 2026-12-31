#!/usr/bin/env python3
"""Construct a fixed pivot and tangent proof without elimination.
Each column is indexed by the *free* mode, i, its old value z, and its
new value t. Output slots are j,k,l plus a row in the two differences.
Exhaust the 64+128 representative signs and the optional three new edges.
"""
from itertools import product
from collections import Counter,defaultdict

words=list(product(range(3),repeat=4))
code=[words.index((i,j,(i+j)%3,(2*i+j)%3)) for i,j in product(range(3),repeat=2)]
base=[7,11,21,27,40,53]
extras=[w+27 for w in (7,11,21)]
D=[1,2,3]
# Free mode 3 means (1,2), free 1 means (2,3), free 2 means (1,3).
direction={3:(-1,-1),1:(1,0),2:(0,1)}
def action(entries,z,i,h,t):
    out=Counter()
    for a,c in entries.items():
        w=words[a]
        if (w[0],w[z])!=(i,h): continue
        y=tuple(w[k] if k!=z else t for k in D)
        for l,coef in enumerate(direction[z]): out[y,l]+=coef*c
    return out
def normalized(F,R,z,i,h,t):
    C=action(F,z,i,h,t)
    if i==1:
        a,=[a for a in (7,11,21) if words[a][z]==h]
        u=R.get(a+27,0)*R[a]
        C.subtract({k:u*v for k,v in action(F,z,0,h,t).items()})
    return {x:v for x,v in C.items() if v}
def check(R):
    cols=defaultdict(list)
    for z,i,h,t in product(D,range(3),range(3),range(3)):
        col=normalized(R,R,z,i,h,t)
        if i==2: assert not col; continue
        y,={x[0] for x in col}
        cols[y].append((col.get((y,0),0),col.get((y,1),0)))
    assert set(cols)=={y for y in product(range(3),repeat=3)
                       if not (y[1]-y[0])%3==(y[2]-y[1])%3==1}
    assert Counter(map(len,cols.values()))=={2:18,3:6}
    for c in cols.values():
        (a,b),(s,t)=c[:2]
        assert abs(a*t-b*s)==1
    T={x:1 for x in code}
    out=[]
    for F in [R,T]:
        J=Counter()
        for z in D: J.update(normalized(F,R,z,1,0,0))
        out.append({x:v for x,v in J.items() if v})
    assert not out[0]
    assert out[1][(0,1,2),0]==1
def main():
    results=Counter()
    for signs in product((-1,1),repeat=6):
        for extra in product((-1,0,1),repeat=3):
            R=dict(zip(base,signs))
            R.update({x:v for x,v in zip(extras,extra) if v})
            check(R)
            results[len(R),(extra[1:]==(0,0))]+=1
    assert results[6,True]==64 and results[7,True]==128
    print("All 48 unit pivots and a fixed +1 tangent, without Gaussian elimination.")
    print("Counts by (support size, original representative)",sorted(results.items()))
    print("All three optional bridges together",sum(results.values()))
if __name__=="__main__": main()
