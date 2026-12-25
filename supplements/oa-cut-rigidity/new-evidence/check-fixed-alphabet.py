"""Check the list bound directly on actual words, including multi-preimage images."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random

def subsets(items, t):
    return (sum(1<<i for i in L) for L in combinations(items,t))

def bits(z):
    while z:
        bit = z & -z
        yield bit.bit_length()-1
        z ^= bit

def dist(a,b):
    return sum(x!=y for x,y in zip(a,b))

def trial(k,h,delta,C,x):
    n=2*k; full=(1<<n)-1; D=k+delta
    assert x not in C and all(dist(a,b)>=D for a,b in combinations(C,2))
    assert all(0<=v<h for c in [*C,x] for v in c)
    B=[sum(1<<i for i in range(n) if c[i]!=x[i]) for c in C]
    live={}
    for S in subsets(range(n),k):
        right=[i for i,m in enumerate(B) if not(m & (full^S))]
        left=[i for i,m in enumerate(B) if not(m & S)]
        assert len(right)<=1 and len(left)<=1
        if left and right: live[S]=right[0]
    worst=gt=cases=0
    for t in range(1,k+1):
        g=Fraction(D-2*t)-(1-Fraction(1,h))*(k-t)
        w=Fraction(comb((k+delta)//2,t)+comb((k+delta+1)//2,t),2)
        if g<=0 or w==0: continue
        pre=defaultdict(set)
        for S,v in live.items():
            for Z in subsets(bits(B[v]),t):
                Y=S^Z
                assert S==Y|B[v] and (B[v] & ~Y)==Z and v not in pre[Y]
                pre[Y].add(v)
        maxlist=max(map(len,pre.values()),default=0)
        bound=Fraction(D-2*t)/g
        assert maxlist<=bound
        assert w*len(live)<=sum(map(len,pre.values()))<=bound*comb(n,k-t)
        cases+=1;gt+=(t>=delta);worst=max(worst,maxlist)
    return cases,gt,worst, len(live)

if __name__=='__main__':
    rng=Random(252562)
    count=checks=extended=maxpre=0
    for k in range(2,8):
        n=2*k
        for h in (2,3,4,5):
            for delta in range(1,k+1):
                u=tuple(rng.randrange(h) for _ in range(n)); v=list(u)
                for i in rng.sample(range(n), k+delta):
                    v[i]=(u[i]+rng.randrange(1,h))%h
                v=tuple(v)
                S=set(rng.sample(range(n),k));x=tuple(u[i] if i in S else v[i] for i in range(n))
                C=[u,v]
                for _ in range(200):
                    c=tuple(rng.randrange(h) for i in range(n))
                    if c!=x and all(dist(c,a)>=k+delta for a in C): C.append(c)
                c,e,m,g=trial(k,h,delta,C,x);assert g>=2
                count+=1;checks+=c;extended+=e;maxpre=max(m,maxpre)
    # Extended ternary RS(4,2): all cuts visible for any of the 72 off-words.
    C=[(a,(a+b)%3,(a+2*b)%3,b) for a,b in product(range(3),repeat=2)]
    for x in product(range(3), repeat=4):
        if x in C: continue
        c,e,m,g=trial(2,3,1,C,x);assert g==6
        count+=1;checks+=c;extended+=e;maxpre=max(m,maxpre)
    assert maxpre>1 and extended>0
    print(f'PASS: {count} actual finite-alphabet cases; {checks} list-shadow bounds; {extended} at t >= delta. Largest observed image multiplicity {maxpre}.')
    print('Extended ternary length-4 code: 72 off-words each visible on all 6 cuts (small dimension is not ruled out).')
