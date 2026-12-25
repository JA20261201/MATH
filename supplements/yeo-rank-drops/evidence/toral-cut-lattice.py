#!/usr/bin/env python3
"""Exact controls on actual toral hosts; not an enumeration of all integer matrices."""
from collections import Counter
from itertools import product
from random import Random
from sympy import Matrix, eye, zeros, ZZ
from sympy.matrices.normalforms import hermite_normal_form

rng=Random(750011)
ct=Counter()
def check(gaps,cyclic):
    # Rotate the full fiber preceding the first gap to position 0.
    occ=[2]
    runs=[]
    for j,r in enumerate(gaps):
        runs.append(list(range(len(occ),len(occ)+r)))
        occ += [1]*r
        if j<len(gaps)-1 or not cyclic: occ += [2]
    if not cyclic:
        occ += [1]*rng.randrange(3) + [0]*(1+rng.randrange(3)) + [1]*rng.randrange(3)
    k=len(occ)
    if k<5:return
    H=zeros(2*k)
    eps=[rng.choice((-1,1)) for _ in range(k)]
    for i in range(k):
        for s,t in product(range(2),repeat=2):
            a,b=2*i+s,2*((i+1)%k)+t
            H[a,b]=H[b,a]=eps[i]*(1-2*t)
    choose=[rng.randrange(2) for _ in range(k)]
    O=[2*i+t for i,z in enumerate(occ) for t in range(2) if z==2 or (z==1 and t==choose[i])]
    M=sorted(set(range(2*k))-set(O)); idx={v:i for i,v in enumerate(M)}
    X=H.extract(O,M); L=hermite_normal_form(X.T)
    # L is a column basis. Fraction-free square full-rank system for coordinates.
    left=(L.T*L).inv()*L.T
    def member(v):
        c=left*v
        return L*c==v and all(x.q==1 for x in c)
    axes=eye(len(M))
    odd=[];even=[]
    for run in runs:
        for j,i in enumerate(run): (odd if j%2==0 else even).append(idx[2*i+1-choose[i]])
    for j in even:assert member(axes[:,j])
    for j in odd:assert member(2*axes[:,j])
    for j in odd[1:]:assert member(axes[:,j]-axes[:,odd[0]])
    if cyclic:
        assert k==2*len(odd) and L.rows==L.cols and abs(L.det())==2
        for j in odd:assert not member(axes[:,j])
    Mset=set(M)
    for run in runs:
        for target in run:
            t=[0]*k
            for i in run:
                # missing-index zero => lambda=t_i-eps*t_prev ; one => lambda=t_i+eps*t_prev
                m=1-choose[i]
                t[i]=int(i==target) - (2*m-1)*eps[i-1]*t[i-1]
            lam=Matrix([t[i]+(2*s-1)*eps[i-1]*t[i-1] for i in range(k) for s in range(2)])
            assert (2*eye(2*k)+H)*lam==zeros(2*k,1)
            assert lam.extract(M,[0])==axes[:,idx[2*target+1-choose[target]]]
            ct['kernel_evaluations']+=1
    ct['cycle' if cyclic else 'arc']+=1
    ct['exceptional' if len(odd)<5 else 'rigid']+=1

for gaps in ((5,),(7,),(9,),(11,),(13,),(1,1),(1,3),(3,3),(1,5),(3,5),(1,1,1),(1,1,3),(1,3,5),(1,1,1,1),(1,1,1,3),(1,1,1,1,1),(3,3,3,3)):
    for _ in range(2):
        check(gaps,True)
        if len(gaps)>=2:check(gaps,False)
# Verify the sharp exception on all short parity-lattice generators.
S=Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2
assert S.T*S==eye(4) and not all(x.q==1 for x in S)
for i in range(4):
    for j in range(i+1,4):
        for z in (1,-1):
            assert all(x.q==1 for x in S*(eye(4)[:,i]+z*eye(4)[:,j]))
print('toral cut lattice controls:',dict(sorted(ct.items())))
print('D4 Hadamard exception checked; no full q33 or realizability claim.')
