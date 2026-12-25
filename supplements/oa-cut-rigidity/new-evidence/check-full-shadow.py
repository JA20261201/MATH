from itertools import combinations
from math import comb
from fractions import Fraction as F
from random import Random
def binom(n,r): return comb(n,r) if 0<=r<=n else 0
def full(k,a,b,t):
    return sum(binom(k-b,j)*binom(a+b,b-(t-j)) for j in range(t+1))
def weight(k,a,b): return F(2*k-a-b,2)+(F(b,a+1)+F(a,b+1))/2
def masks(k,q): return [sum(1<<i for i in z) for z in combinations(range(2*k),q)]
def checker(k,s,fam):
    U=(1<<(2*k))-1; cuts=masks(k,k); groups={}
    for z in cuts:
        L=[i for i,x in enumerate(fam) if not z&~x]
        R=[j for j,x in enumerate(fam) if not (U^z)&~x]
        assert len(L)<=1 and len(R)<=1
        if L and R: groups.setdefault((L[0],R[0]),[]).append(z)
    n=sum(map(len,groups.values()))
    for t in range(1,k-s):
        supports=set()
        for (i,j),zz in groups.items():
            a=fam[i].bit_count()-k; b=fam[j].bit_count()-k
            assert len(zz)==comb(a+b,b)
            actual={u for z in zz for u in masks(k,k-t) if not u&~z}
            assert len(actual)==full(k,a,b,t)
            assert not actual&supports
            supports|=actual
        assert len(supports)<=comb(2*k,k-t)
    assert F(n,len(cuts)) <= F(k,k+1)/weight(k,s//2,s-s//2)
    return n
def families(k,s,depth=None):
    cand=[x for x in range(1,2**(2*k)-1) if x.bit_count()>=k]
    def rec(tail,prefix):
        yield prefix
        if depth is not None and len(prefix)>=depth:return
        for i,z in enumerate(tail):
            yield from rec([y for y in tail[i+1:] if (y&z).bit_count()<=s],prefix+[z])
    return rec(cand,[])
for k in (2,3,4):
    for s in range(k-1):
        ct=0;mx=0
        for fam in families(k,s,None if k<=3 else 3):
            ct+=1; mx=max(mx,checker(k,s,fam))
        print(k,s,ct,mx,comb(2*k,k),flush=True)
for k in range(2,100):
    gprev=None
    for u in range(k-1):
        g=weight(k,u//2,u-u//2)
        assert all(weight(k,a,u-a)>=g for a in range(u+1))
        assert gprev is None or g<=gprev
        gprev=g
    al=F(k,k+1)/gprev
    if k%2:assert al==F(2,k+5)
    else: assert al==F(2*k*k,(k+1)*(k*k+4*k-4))
    for d in range(2,15):
        if k>=2*d*d-5: assert al<=F(1,d*d)
print('PASS parity, thresholds, full shadows')
