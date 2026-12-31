#!/usr/bin/env python3
"""Exact finite audit of repeated-slot identities and degree-8 consequences.
No CP decomposition or geometric transfer formalization is implied."""
from itertools import combinations,product
from collections import Counter
PAIRS=list(combinations(range(3),2))
def base(i,j,k,sign,signed):
    c=Counter()
    for w,v in [((i,j,k),1),((j,i,k),sign),((i,k,j),signed),((j,k,i),signed*sign),((k,i,j),1),((k,j,i),sign)]:
        c[w]+=v
    return dict((k,v)for k,v in c.items()if v)
for i,j in PAIRS:
    for k in (i,j):
        p=base(i,j,k,1,1)
        assert len(p)==3 and set(p.values())=={2}
        assert base(i,j,k,-1,-1)=={}
    k=next(t for t in range(3)if t not in (i,j))
    p=Counter(base(i,j,k,-1,-1));p.update(base(i,k,j,-1,-1))
    assert all(x==0 for x in p.values())
print('All positive repeated and negative repeated/distinct leading identities PASS.')
def exps(d):
    return [(i,j,d-i-j)for i in range(d+1)for j in range(d-i+1)]
B=exps(8);idx={x:i for i,x in enumerate(B)}
def mulmono(i,d):
    return tuple(int(k==i)*d for k in range(3))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def times(A,b):return {plus(a,b)for a in A}
def symsum(a,b):return a^b
def bits(p):return sum(1<<idx[x]for x in p)
def rk(rows):
    piv={}
    for x in rows:
        while x:
            h=x.bit_length()-1
            if h in piv:x^=piv[h]
            else:piv[h]=x;break
    return len(piv)
# Positive-swap cubic constraints kill every mixed monomial by degree 8.
R=[]
for i,j in PAIRS:
    for k in (i,j):
        z=plus(plus(mulmono(i,1),mulmono(j,1)),mulmono(k,1))
        R.extend(bits({plus(z,a)})for a in exps(5))
assert len(B)-rk(R)==3
print('Positive-swap degree-eight quotient dimension 3.')
# For each pair, all possible sums of three diagonal square corrections
# are represented by an arbitrary 3-bit square vector (8^3 choices).
hist=Counter()
for mask in range(512):
    H={}
    for k,(i,j)in enumerate(PAIRS):
        h={plus(mulmono(i,1),mulmono(j,1))}
        for t in range(3):
            if mask>>(3*k+t)&1:h.add(mulmono(t,2))
        H[i,j]=H[j,i]=h
    cubics=[]
    for i,j in PAIRS:
        cubics.extend(times(H[i,j],mulmono(t,1))for t in (i,j))
        k=next(t for t in range(3)if t not in (i,j))
        cubics.append(times(H[i,j],mulmono(k,1))^times(H[i,k],mulmono(j,1)))
        cubics.append(times(H[j,i],mulmono(k,1))^times(H[j,k],mulmono(i,1)))
    dim=len(B)-rk(bits(times(c,a))for c in cubics for a in exps(5))
    assert dim<=3
    hist[dim]+=1
assert sum(hist.values())==512
print('Negative-swap all 512 square-correction choices: degree-eight dimensions',sorted(hist.items()))
print('PASS.')
