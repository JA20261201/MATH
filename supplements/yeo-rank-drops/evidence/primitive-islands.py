#!/usr/bin/env python3
"""Exhaustive *host mask* checks and independent integral examples; not a proof over all error matrices."""
from fractions import Fraction
from collections import Counter
from itertools import product
from random import Random

def host(kind, k):
    n=k if kind=='S' else 2*k
    w=[[0]*n for _ in range(n)]
    def edge(i,j,z): w[i][j]=w[j][i]=z
    if kind=='T':
        for i in range(k):
            for s,t in product(range(2), repeat=2):
                edge(2*i+s, 2*((i+1)%k)+t, 1 if t==0 else -1)
    elif k==14:
        for i in range(7):
            for d,z in ((0,1),(1,1),(3,1),(-1,-1)):
                edge(i,7+(i+d)%7,z)
    elif k==16:
        for i in range(16):
            for j in range(4): edge(i,i^(1<<j), (-1)**((i&((1<<j)-1)).bit_count()))
    else: raise ValueError((kind,k))
    assert all(w[i][i]==0 for i in range(n))
    assert all(sum(x*y for x,y in zip(a,b))==4*(i==j)
               for i,a in enumerate(w) for j,b in enumerate(w))
    return w

def bitmasks(w):
    return [sum(1<<j for j,x in enumerate(row) if x) for row in w]
def bits(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask^=b
def comp(mask,adj):
    reached=0;front=mask&-mask
    while front:
        reached |= front
        near=0
        for i in bits(front): near|=adj[i]
        front=near&mask&~reached
    return reached
def peel(rows):
    marked=0
    while True:
        nxt=marked
        for row in rows:
            rest=row & ~marked
            if rest and not (rest & (rest-1)): nxt|=rest
        if nxt==marked:return marked
        marked=nxt
def audit_masks(kind,k,expected):
    adj=bitmasks(host(kind,k));n=len(adj);full=(1<<n)-1;ct=Counter();best=Fraction();attained=0
    for keep in range(1,full):
        ct['proper']+=1
        if comp(keep,adj)!=keep:continue
        ct['connected']+=1;miss=full^keep
        rows=[adj[i]&miss for i in bits(keep)]
        marked=peel(rows)
        rem=miss
        while rem:
            c=comp(rem,adj)
            if c&~marked==0:break
            rem^=c
        if rem:ct['rejected']+=1;continue
        ct['survived']+=1;B=sum(row.bit_count() for row in rows)
        ratio=Fraction(keep.bit_count(),B)
        if ratio>best:best=ratio;attained=0
        if ratio==best:attained+=1
    assert ct['connected']==ct['rejected']+ct['survived'] and ct['proper']==(1<<n)-2 and best==expected
    print(f'{kind}{n}: proper={ct["proper"]} connected={ct["connected"]} primitive-component={ct["rejected"]} survived={ct["survived"]} maximum={best} masks_at_max={attained}')

def compare_smith():
    from sympy import Matrix, ZZ, eye, zeros
    from sympy.matrices.normalforms import smith_normal_form

    H=Matrix(host('T',11)); n=H.rows
    # The six consecutive singleton fibers have a connected missing island. The
    # empty fiber outside the retained arc contains two other missing vertices.
    occ=(2,2,1,1,1,1,1,1,2,2,0)
    O=[2*f+i for f,z in enumerate(occ) for i in range(z)]
    M=[i for i in range(n) if i not in O]
    J=[2*f+1 for f in range(2,8)]
    assert set(J)<set(M)
    X=H.extract(O,M); S=H.extract(O,O); K=H.extract(M,M)
    # Direct unit rows are not always available for the middle two; recover a
    # signed integer witness by row peeling, independently of graph signs.
    marked={}
    while True:
        old=len(marked)
        for i in range(X.rows):
            row=X.row(i);free=[j for j in range(X.cols) if row[j] and j not in marked]
            if len(free)!=1:continue
            j=free[0];v=eye(X.rows)[:,i]
            for l in marked:v-=row[l]*marked[l]
            marked[j]=row[j]*v
        if len(marked)==old:break
    I=eye(n)
    Jm=[M.index(j) for j in J]; E=eye(len(M))[:,Jm]; T=Matrix.hstack(*(marked[j] for j in Jm))
    assert X.T*T==E and K*E==E*K.extract(Jm,Jm)
    Tfull=I[:,O]*T
    rng=Random(74011);checks=0;strict=0;geostrict=0
    def sig(B):
        return [abs(int(v)) for v in smith_normal_form(B,domain=ZZ).diagonal()]
    def high(ds,m):return sum(x%(1<<m)==0 for x in ds)
    for case in range(36):
        z=1+case%3
        B=Matrix(z,z,[rng.choice((0,0,4,8,16,32,-1,2)) for _ in range(z*z)])
        Z=Matrix(len(M),z,[rng.choice((-2,-1,0,1,2)) for _ in range(len(M)*z)])
        if case%6==0:
            B=zeros(z,z)
            for j in set(range(len(M)))-set(Jm):
                for c in range(z):Z[j,c]=0
            Z[Jm[0],0]=1
        raw=I[:,M]*Z
        keep=raw.copy()
        for j in J:
            for c in range(z):keep[j,c]=0
        def square(Y):
            return (2*I+H).row_join(Y).col_join(zeros(z,n).row_join(B))
        C=square(raw);Cp=square(keep);Wp=Cp-2*eye(n+z)
        L=(I[:,J]).col_join(zeros(z,len(J)))
        Tf=Tfull.col_join(zeros(z,len(J)))
        Lam=-Tf.T*(2*eye(n+z)-Wp)
        assert Lam*Cp==zeros(len(J),n+z) and Lam*L==eye(len(J))
        assert Wp*Wp*L==4*L
        ds,dp=sig(C),sig(Cp)
        assert dp.count(0)>=ds.count(0);geostrict+=dp.count(0)>ds.count(0)
        assert sum(v*v for v in C-4*eye(n+z))-sum(v*v for v in Cp-4*eye(n+z))==sum(v*v for v in raw-keep)
        for m in range(1,9):
            assert high(dp,m)>=high(ds,m)
            strict+=high(dp,m)>high(ds,m);checks+=1
    assert strict and geostrict
    print(f'local partial clearing: constructed matrices=36 mixed Smith layers={checks} strict={strict} rational strict={geostrict}')
if __name__=='__main__':
    for (t,k),x in [(('T',3),Fraction(1,2)),(('T',4),Fraction(3,4)),(('S',14),Fraction(11,12)),(('S',16),Fraction(11,12))]:
        audit_masks(t,k,x)
    compare_smith()
