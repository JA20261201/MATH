"""Independent integer Smith checks of multi-layer bordering (no approximation)."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

def val(a):
    assert a
    k=abs(int(a)); return (k&-k).bit_length()-1

def vals2(t):
    a,b,c,e=t
    h=gcd(gcd(a,b),gcd(c,e)); det=a*e-b*c
    return [] if not h else [val(h)]+([val(det//h)] if det else [])

def vals(M):
    if not M.rows:return []
    return [val(v) for v in smith_normal_form(M,domain=ZZ).diagonal() if v]

def perp(a,b):
    h=gcd(a,b); return (-b//h,a//h)

def check(n,av,cv,fv,b,stats):
    z=n-len(av); g=n-len(cv); c=z-len(fv); e=sum(v>=b for v in av)
    def B(t):return sum(min(t,v) for v in av)
    j=sum(v>b for v in cv)
    old=max(B(b),g+j-c+B(b)-e)
    vD=sum(fv)
    for s in range(1,b+1):
        T=sum(min(s,max(0,v-b)) for v in cv)
        F=s*c+sum(min(s,v) for v in fv)
        cost=s*e+sum(max(0,s+v-b) for v in av if v<b)
        assert abs(s*g+T-F)<=cost
        assert cost==B(b)-B(b-s)
        new=s*(g-c)+T+B(b-s)
        assert new<=B(b)+vD
        stats['cases']+=1
        stats['strict']+=new>old
        stats['equality']+=new==B(b)+vD
        stats['strict_singular']+=new>old and g>0
        stats['strict_finite']+=new>old and j>0

def exact_2x2():
    stats=Counter()
    for a,b,c,d in product(range(-4,5),repeat=4):
        av=vals2((a,b,c,d))
        if not av:fv=[0,0]   # ordinary pairing F=I
        elif len(av)==2:fv=[]
        else:
            x,y=perp(*((a,b) if a or b else (c,d)))
            v,w=perp(*((a,c) if a or c else (b,d)))
            f=x*v+y*w; fv=[val(f)] if f else []
        for k in (1,2,3,4):
            D=1<<k; cv=vals2((a+D,b,c,d+D))
            check(2,av,cv,fv,k,stats)
    print('6561 two-square integer matrices; layer checks:',dict(stats))
    assert stats['cases']==65610 and stats['strict'] and stats['strict_singular']

def structured():
    # With A=D0 Q^-1 and Q unimodular, A transforms to D0 by right Q,
    # C to D0+2^b Q, bottom zero-kernel pairing to Q[rank:,rank:].
    rng=Random(178031); st=Counter()
    for trial in range(520):
        n=rng.randint(2,7); k=rng.randint(1,5); D=1<<k
        rank=rng.randrange(n+1)
        entries=[rng.choice([-1,1])*rng.choice([1,3,5])*2**rng.randrange(k+3) for _ in range(rank)]
        Q=Matrix.eye(n)
        for _ in range(4*n):
            a,h=rng.sample(range(n),2); w=rng.choice([-2,-1,1,2])
            Q[a,:]=Q[a,:]+w*Q[h,:]
        assert abs(Q.det())==1
        S=Matrix.diag(*(entries+[0]*(n-rank)))
        av=sorted(val(x) for x in entries)
        cv=vals(S+D*Q);fv=vals(Q[rank:,rank:])
        check(n,av,cv,fv,k,st)
    print('520 seeded Smith-coordinate controls, dimensions 2..7:',dict(st))
    assert st['cases']>=520 and st['strict']>0
if __name__=='__main__':
    exact_2x2(); structured()
