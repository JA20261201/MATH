#!/usr/bin/env python3
"""Finite controls use unimodular kernels of the signed adjacency, not bond bases."""
from collections import Counter
from itertools import product
from random import Random
from sympy import Matrix, ZZ, eye, zeros
from sympy.matrices.normalforms import smith_normal_decomp, smith_normal_form
rng = Random(753113)
stats = Counter()
def prediction(mask, signs):
    k = len(mask)
    F = [i for i,m in enumerate(mask) if m == 3]
    if not F:
        if 0 in mask: return (0, ())
        twist = 1
        for i in range(k):
            twist *= signs[(i-1)%k] * (1 if mask[i]==1 else -1)
        if k%2 == 0:
            return (1,(2,)) if twist == 1 else (0,())
        return (0,(4,)) if twist == 1 else (1,())
    gaps = []
    for j,i in enumerate(F):
        nxt = F[(j+1)%len(F)]
        gap = [mask[(i+s)%k] for s in range(1,(nxt-i-1)%k+1)]
        if 0 not in gap: gaps.append(len(gap))
    r = len(gaps); ne = sum(g%2 == 0 for g in gaps)
    if 0 in mask: return (r,(2,) if ne else ())
    if not ne: return (r,(2,))
    return (r,(4,) if ne%2 else (2,2))
def check(mask, signs):
    k=len(mask)
    H=zeros(2*k)
    for i in range(k):
        for u,v in product(range(2),repeat=2):
            a,b=2*i+u,2*((i+1)%k)+v
            H[a,b]=H[b,a]=signs[i]*(1-2*v)
    O=[2*i+u for i,m in enumerate(mask) for u in (0,1) if (m>>u)&1]
    T=[i for i in range(2*k) if i not in O]
    X=H.extract(T,O)
    d,l,v=smith_normal_decomp(X,domain=ZZ)
    r=sum(x!=0 for x in d.diagonal()) if d.rows and d.cols else 0
    W=v[:,r:]
    assert X*W==zeros(X.rows,W.cols)
    C=2*eye(len(O))+H.extract(O,O)
    U=v.inv()*C*W
    assert U[:r,:]==zeros(r,W.cols)
    E=U[r:,:]
    if E.rows:
        assert E*E==4*E
        diag=[abs(int(d)) for d in smith_normal_form(E,domain=ZZ).diagonal()]
    else: diag=[]
    actual=(diag.count(0),tuple(x for x in diag if x>1))
    predicted=prediction(mask,signs)
    assert actual==predicted,(mask,signs,actual,predicted)
    stats['matrices']+=1; stats['free-rank positive']+=actual[0]>0
    stats[str(actual[1])]+=1
for k in (5,6,7,8,9):
    # Sample all-singleton masks with both holonomies and randomized vertex signs.
    for _ in range(12):
        m=[rng.choice([1,2]) for i in range(k)]
        a=[rng.choice([-1,1]) for i in range(k)]
        check(m,a); a[0]*=-1; check(m,a)
    # Connected arbitrary cyclic masks or one occupied arc, including adjacent fulls.
    for _ in range(60):
        m=[rng.choice([1,2,3,3]) for i in range(k)]
        if rng.random()<0.45:
            cut=rng.randrange(1,k)
            m[cut:]=[0]*(k-cut)
        if m==[3]*k:m[0]=1
        a=[rng.choice([-1,1]) for i in range(k)]
        check(m,a)
print('Direct unimodular-kernel / Smith controls')
for k,v in sorted(stats.items()): print(k,v)
