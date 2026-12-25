#!/usr/bin/env python3
"""Exact finite regression for the residual-component cofactor proof (stdlib only)."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from random import Random
from collections import Counter

def trans(A): return [list(c) for c in zip(*A)]
def rref(A):
    A=[list(map(F,r)) for r in A]
    n=len(A); m=len(A[0]) if n else 0
    piv=[]; h=0
    for j in range(m):
        k=next((i for i in range(h,n) if A[i][j]),None)
        if k is None: continue
        A[h],A[k]=A[k],A[h]
        a=A[h][j]; A[h]=[v/a for v in A[h]]
        for i in range(n):
            if i!=h and A[i][j]:
                a=A[i][j]; A[i]=[x-a*y for x,y in zip(A[i],A[h])]
        piv.append(j); h+=1
        if h==n: break
    return A,piv
def rank(A): return len(rref(A)[1]) if A else 0
def kernel_rows(A):
    n=len(A); H,p=rref(A); cols=[]
    for j in range(n):
        if j in p: continue
        u=[F(0)]*n; u[j]=F(1)
        for k,i in enumerate(p): u[i]=-H[k][j]
        scale=lcm(*(t.denominator for t in u)); cols.append([int(scale*t) for t in u])
    return trans(cols) if cols else [[] for _ in range(n)]
def det(A):
    if not A:return 1
    A=[r[:] for r in A]; n=len(A); sign=1; old=1
    for j in range(n-1):
        k=next((i for i in range(j,n) if A[i][j]),None)
        if k is None: return 0
        if k!=j:A[k],A[j]=A[j],A[k];sign=-sign
        piv=A[j][j]
        for i in range(j+1,n):
            for h in range(j+1,n): A[i][h]=(A[i][h]*piv-A[i][j]*A[j][h])//old
        old=piv
    return sign*A[-1][-1]
def primitive(W):
    n=len(W); g=len(W[0]); minors={}
    for ix in combinations(range(n),g):
        x=abs(det([W[i][:] for i in ix]))
        if x:minors[ix]=x
    denom=gcd(*minors.values()); return {i:v//denom for i,v in minors.items()}
def strong_order(A):
    n=len(A); reach=[{i}|{j for j in range(n) if A[i][j]} for i in range(n)]
    for k in range(n):
        for i in range(n):
            if k in reach[i]:reach[i]|=reach[k]
    blocks=[]; seen=set()
    for i in range(n):
        if i not in seen:
            B=[j for j in range(n) if j in reach[i] and i in reach[j]]
            blocks.append(B);seen.update(B)
    return sorted(blocks,key=lambda B:-len(reach[B[0]]))
class DSU:
    def __init__(self,n):self.p=list(range(n));self.c=n
    def get(self,x):
        while x!=self.p[x]:
            self.p[x]=self.p[self.p[x]];x=self.p[x]
        return x
    def add(self,i,j):
        i,j=self.get(i),self.get(j)
        if i==j:return False
        self.p[i]=j;self.c-=1;return True
def increments(W,blocks):
    z=[];dims={}
    for B in blocks:
        a=rank(z);z.extend(W[i] for i in B);dims[tuple(B)]=rank(z)-a
    return dims
def check(A,d):
    n=len(A); C=[[a+d*(i==j) for j,a in enumerate(row)]for i,row in enumerate(A)]
    W=kernel_rows(C);L=kernel_rows(trans(C));g=len(W[0]);assert g
    blocks=strong_order(A);ll=increments(L,blocks);rr=increments(W,blocks[::-1])
    full={tuple(B):len(B)-rank([[C[i][j]for j in B]for i in B]) for B in blocks}
    uL=sum(full[B]==1 and ll[B] for B in full);uR=sum(full[B]==1 and rr[B] for B in full)
    was_flipped=uL>uR
    if was_flipped:
        A=trans(A);L,W=W,L;blocks=blocks[::-1];ll,rr=rr,ll;uL,uR=uR,uL
    I=[];M=set();arcs=[(i,j,k)for i,row in enumerate(A)for j,a in enumerate(row)for k in range(abs(a))]
    for B in blocks:
        before=len(I)
        for i in B:
            if sum(abs(A[i][j])for j in B)<d+(full[tuple(B)]>=2):continue
            if rank([L[k]for k in I+[i]])>len(I):
                I.append(i);M.update((i,j,k)for j in B for k in range(abs(A[i][j])))
        assert len(I)-before==ll[tuple(B)]
    assert len(I)==g and len(M)>=(d+1)*g-uL
    tree=set();uf=DSU(n)
    for arc in arcs:
        i,j,k=arc
        if arc not in M and uf.add(i,j):tree.add(arc)
    c=uf.c;parts=sorted({uf.get(i)for i in range(n)})
    each=[[i for i in range(n)if uf.get(i)==v]for v in parts]
    assert all(set(B)&set(I) for B in each)
    assert all(rank([W[i]for i in B])==len(set(B)&set(I)) for B in each)
    for arc in sorted(M):
        i,j,k=arc
        if uf.add(i,j):tree.add(arc)
    assert uf.c==1 and len(M&tree)==c-1
    raw=len(M-tree);sigma=sum(a*a-abs(a) for row in A for a in row)
    pi=primitive(L)[tuple(sorted(I))];Q=F(d+1,d);gam=min(Q**(d-1),F(2));best=F(0)
    for J,rj in primitive(W).items():
        marked=sum(a not in tree and (a[0]in I or a[1]in J) for a in arcs)
        best=max(best,Q**(marked+sigma)*rj) # omit left height, as in proof
    assert best>=Q**raw*gam**max(c,uR)
    assert best>=Q**((d+1)*g-1)*gam
    return (n,g,c,uL,uR,was_flipped,best,pi)
def zero(n):return [[0]*n for i in range(n)]
def paired(k,d,weighted=False):
    n=2*k;C=zero(n)
    for i in range(k):
        C[2*i+1][2*i]=-1-(weighted and i%2);C[2*i+1][2*i+1]=1
    for i in range(k):
        C[2*i]=[a+b for a,b in zip(C[2*i+1],C[2*((i+1)%k)+1])]
    return [[v-d*(i==j)for j,v in enumerate(row)]for i,row in enumerate(C)]
def make(seed=7041):
    rng=Random(seed)
    for d in [3,4,5,8]:
        yield d,[[-d]]
        yield d,[[-1]*d for _ in range(d)]
        for k in [2,3,4]:
            for w in [False,True]:
                A=paired(k,d,w);yield d,A;yield d,trans(A)
        for n in range(2,7):
            for trial in range(6):
                # Unit lower/upper triangular conjugation of eigenvalue diagonals.
                A=zero(n)
                for i in range(n):A[i][i]=-d if i<n//2 else i+1
                for _ in range(3*n):
                    i,j=rng.sample(range(n),2);eps=rng.choice([-1,1])
                    for k in range(n):A[i][k]+=eps*A[j][k]
                    for k in range(n):A[k][j]-=eps*A[k][i]
                # Weak connectivity is a theorem hypothesis.
                uf=DSU(n)
                for i,row in enumerate(A):
                    for j,v in enumerate(row):
                        if v:uf.add(i,j)
                if uf.c==1:yield d,A
    # Directed chains including a lost diagonal null direction and asymmetry.
    for d in [3,4,5]:
        for c in [1,2,-1]:
            A=zero(5)
            for i in range(4):A[i][i]=-d
            for i in [0,1,2]: A[i][i+1]=c
            A[3][4]=1; A[4][4]=1
            yield d,A;yield d,trans(A)
        # Two SCCs: scalar source of nullity one points at a rank-one C block
        # of nullity two; exactly one unit of low-SCC filtration is asymmetric.
        A=[[-d,1,0,0],[0,1-d,1,1],[0,1,1-d,1],[0,1,1,1-d]]
        yield d,A;yield d,trans(A)
if __name__=='__main__':
    summary=Counter();m=Counter()
    for d,A in make():
        n,g,c,ul,ur,flip,best,pi=check(A,d)
        if n==d==4 and all(a==-1 for row in A for a in row):assert best==F(5,4)**7
        summary[d]+=1;m['residual_split']+=c>1;m['g>=2']+=g>=2;m['flipped']+=flip;m['max_g']=max(m['max_g'],g)
    print('exact connected matrices by d:',dict(sorted(summary.items())))
    print('total',sum(summary.values()),dict(sorted(m.items())))
    print('same-tree residual/SCC payments checked; -J4 exact 7; all tests passed')
