#!/usr/bin/env python3
"""Integer arithmetic for SixPair.md. Standard library only."""
from itertools import product, combinations
from math import prod
import sys

A=[[1,0,0,-1,1,0,-1,1],[0,1,0,1,0,1,1,-1],[0,0,1,0,-1,1,1,-1]]
B=[[0,0,1,1,0,-1,-1,0],[0,1,-1,-1,-1,-1,0,0],[1,-1,0,1,0,0,-1,-1]]
C=[[1,-1,1,1,0,-1,-1,0],[-1,1,1,0,1,0,1,0],[0,0,-1,-1,0,0,-1,-1]]
D=[[0,1,0,-1,1,-1,0,-1],[1,-1,0,1,-1,0,1,1],[0,0,-1,0,1,0,-1,-1]]
W=[-1,-1,-1,1,-1,1,1,1]
FACTORS=[A,B,C,D]
U=[[[0,1,0],[1,0,1],[1,1,0]],[[0,0,1],[0,1,0],[1,0,0]],
   [[0,0,1],[0,1,0],[1,1,1]],[[0,0,1],[0,1,1],[1,1,0]]]
BC=[
 ((1,-1,0),(1,1,-1)), ((1,0,0),(0,1,-1)), ((1,-2,1),(1,0,-1)),
 ((0,1,0),(1,0,0)), ((0,1,0),(0,1,0)), ((0,1,1),(0,0,1)), ((0,0,1),(1,-1,1))]
BD=[
 ((1,1,-1),(1,0,-1)), ((1,0,1),(0,1,-1)), ((1,0,0),(0,1,-2)),
 ((0,1,-2),(1,0,0)), ((0,1,-1),(1,-1,0)), ((0,1,-1),(0,0,1)), ((0,0,1),(1,0,1))]
CD=[
 ((1,0,0),(1,0,0)), ((1,0,1),(0,1,-1)), ((1,-1,1),(0,1,0)),
 ((0,1,0),(1,0,0)), ((0,1,1),(1,-1,1)), ((0,1,-1),(0,0,1)), ((0,0,1),(1,-2,1))]

def det(M):
    """Bareiss with row pivoting. Every division is checked."""
    a=[list(row) for row in M]
    n=len(a)
    assert all(len(row)==n for row in a)
    if not n:return 1
    sign=prev=1
    for k in range(n-1):
        r=next((i for i in range(k,n) if a[i][k]),None)
        if r is None:return 0
        if k!=r:a[r],a[k]=a[k],a[r];sign=-sign
        p=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=p*a[i][j]-a[i][k]*a[k][j]
                assert v%prev==0
                a[i][j]=v//prev
            a[i][k]=0
        prev=p
    return sign*a[-1][-1]

def matmul(X,Y):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*Y)] for row in X]

def tensor(F):
    return {x:sum(W[i]*prod(F[j][x[j]][i]for j in range(4)) for i in range(8))
            for x in product(range(3),repeat=4)}
P=tuple(combinations(range(4),2))
FULL=tuple(range(4))
TRIPLES=tuple(tuple(j for j in FULL if j!=i) for i in FULL)
CI=[list(map(int,s)) for s in ('0123456','0123678','0123458','0123456','0123456','0123456')]
CJ=CI[::-1]
DETS=[1,1,-1,-1,1,1]

def minor(M,I,J):
    return [[M[i][j] for j in J] for i in I]

def pair_index(x,S):
    return 3*x[S[0]]+x[S[1]]

def flat(T,s):
    M=[[None]*9 for _ in range(9)]
    for x,t in T.items():M[pair_index(x,P[s])][pair_index(x,P[5-s])]=t
    return M

def cramer(M,I,J):
    d=det(minor(M,I,J))
    assert abs(d)==1
    forms=[]
    for b in range(9):
        if b in I:continue
        row=[0]*9
        row[b]=d
        for k,a in enumerate(I):
            row[a]=-det(minor(M,I[:k]+[b]+I[k+1:],J))
        forms.append(row)
    assert len(forms)==2 and matmul(forms,M)==[[0]*9]*2
    return forms

def simple_bases():
    first=[[(tuple(u),tuple(v)) for u,v in list(zip(zip(*A),zip(*M)))[:7]]for M in (B,C,D)]
    return first+[BC,BD,CD]

def pair_basis(s,rows):
    return [[a*b for a in x for b in y]for x,y in rows[s]]

def regroup(M,S,I):
    """From a unimodular product-basis chart, explicitly recover the merged
    vectors by Cramer and verify their weighted expansion of every column."""
    R=list(range(7))
    H=minor(S,R,I)
    d=det(H)
    assert abs(d)==1
    V=[]
    for i in R:
        vs=[]
        for col in range(9):
            c=[M[j][col] for j in I]
            vs.append(det(H[:i]+[c]+H[i+1:])//d)
        V.append(vs)
    assert matmul(list(zip(*S)),V)==M
    return V

def incidence(J,forms):
    coords=[dict(zip(J,c)) for c in product(range(3),repeat=len(J))]
    H=[]
    for s,S in enumerate(P):
        if not set(S)<=set(J):continue
        rem=tuple(k for k in J if k not in S)
        for f in forms[s]:
            for y in product(range(3),repeat=len(rem)):
                H.append([f[pair_index(x,S)] if tuple(x[k]for k in rem)==y else 0
                          for x in coords])
    return H

def unit_plan(H,t):
    """Greedy Markowitz-style choice, then independent Bareiss determinant."""
    M=[row[:] for row in H]
    rs=list(range(len(M)))
    cs=list(range(len(M[0])))
    I,J,pivots=[],[],[]
    peak=0
    for _ in range(t):
        a=[sum(map(abs,r))-1 for r in M]
        b=[sum(map(abs,c))-1 for c in zip(*M)]
        _,i,j=min((a[i]*b[j],i,j) for i in range(len(rs))
                   for j in range(len(cs)) if abs(M[i][j])==1)
        rs[0],rs[i]=rs[i],rs[0]
        cs[0],cs[j]=cs[j],cs[0]
        M[0],M[i]=M[i],M[0]
        for r in M:r[0],r[j]=r[j],r[0]
        p=M[0][0]
        pivots.append(p);I.append(rs.pop(0));J.append(cs.pop(0))
        M=[[u-p*r[0]*v for u,v in zip(r[1:],M[0][1:])] for r in M[1:]]
        peak=max(peak,max((abs(y)for r in M for y in r),default=0))
    d=prod(pivots)
    assert abs(d)==1 and det(minor(H,I,J))==d and len(set(I))==len(set(J))==t
    return I,J,d,peak

def certificates(verbose=True):
    T=tensor(FACTORS)
    transformed=[matmul(u,f) for u,f in zip(U,FACTORS)]
    V=tensor(transformed)
    assert [det(m)for m in U]==[1,-1,-1,-1]
    assert max(abs(y)for f in transformed for r in f for y in r)==1
    assert sum(v!=0 for v in V.values())==36 and max(map(abs,V.values()))==1
    M=[flat(T,s) for s in range(6)]
    assert [det(minor(m,i,j))for m,i,j in zip(M,CI,CJ)]==DETS
    forms=[cramer(m,i,j) for m,i,j in zip(M,CI,CJ)]
    rows=simple_bases()
    signs=[];weights=[]
    for s,m in enumerate(M):
        B0=pair_basis(s,rows)
        assert matmul(forms[s],list(zip(*B0)))==[[0]*7]*2
        signs.append(det(minor(B0,range(7),CI[s])))
        weights.append(regroup(m,B0,CI[s]))
    assert signs==[-1,1,1,-1,1,-1]
    if verbose:
        print('eight products, flattened tensor',list(T.values()))
        print('unimodular transform dets',[det(m)for m in U],'unit entries',sum(v!=0 for v in V.values()))
        print('cuts',DETS,'product basis minors',signs)
        print('all six seven-term integer regroupings reconstructed and checked')
        print('Cramer forms',forms)
    cert=[]
    for J,d in zip((*TRIPLES,FULL),(-1,-1,-1,1,1)):
        H=incidence(J,forms)
        t=18 if len(J)==3 else 80
        I,L,a,peak=unit_plan(H,t)
        assert a==d
        if len(J)==4:
            assert matmul(H,[[x] for x in T.values()])==[[0]]*108
        if verbose:
            print('slots',''.join('ABCD'[i] for i in J),'shape',len(H),len(H[0]),
                  'unit minor',t,'det',a,'peak',peak)
            print('row indices',I)
            print('column indices',L)
        cert.append((I,L,a))
    return forms,cert

def gf2_basis(rows):
    """Reduced rows packed in Python integers, pivot = largest set bit."""
    piv={}
    for x in rows:
        while x:
            h=x.bit_length()-1
            if h in piv:x^=piv[h]
            else:
                piv[h]=x
                break
    return piv

def gf2_normal_basis(columns,width):
    piv=gf2_basis(columns)
    normals=[]
    for j in range(width):
        if j in piv:continue
        x=1<<j
        for i,v in sorted(piv.items()):
            if (x&v).bit_count()%2:x|=1<<i
        normals.append(x)
    return normals

def indices(dims,J):
    return product(*(range(dims[i])for i in J))

def number(dims,J,x):
    ans=0
    for i in J:ans=ans*dims[i]+x[i]
    return ans

def pullback(dims,J,normals):
    for S,forms in normals.items():
        if not set(S)<=set(J):continue
        K=tuple(i for i in J if i not in S)
        for y in indices(dims,K):
            row={i:v for i,v in zip(K,y)}
            for f in forms:
                u=0
                for j,k in f:
                    row[S[0]]=j;row[S[1]]=k
                    u^=1<<number(dims,J,row)
                yield u

def binary_copies(n):
    dims=(3*n,3*n,3*n,3)
    entries=[(3*r+a,3*r+b,3*r+c,d) for (a,b,c,d),z in tensor(FACTORS).items()
             if z%2 for r in range(n)]
    normals={}
    for s,S in enumerate(P):
        cols={}
        for x in entries:
            i=number(dims,P[5-s],x)
            cols[i]=cols.get(i,0)^(1<<number(dims,S,x))
        w=dims[S[0]]*dims[S[1]]
        N=gf2_normal_basis(cols.values(),w)
        assert w-len(N)==7*n
        normals[S]=[[divmod(i,dims[S[1]])for i in range(w)if row>>i&1]for row in N]
    ans=[]
    for J in (*TRIPLES,FULL):
        dim=prod(dims[i]for i in J)
        ans.append(dim-len(gf2_basis(pullback(dims,J,normals))))
    assert ans==[9*n]*4+[n]
    print('shared-D F2',n,'all cut ranks',7*n,'nullities',ans)

def gap(n):
    k=0
    while (max(0,6*n-(41+3*min(2,k))*k))**2>9*k**3:
        k+=1
    return k

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use normal Python with assertions enabled.')
    certificates()
    if '--experimental' in sys.argv:
        print('EXPERIMENTAL shared-output copies: finite checks only; universal rank estimate NOT audited.')
        for i in (1,2,3,4):binary_copies(i)
        print('n,rank of regroupings,experimental arithmetic bound,zero-lift upper')
        for n in (1,8,16,100,1000,10000,1000000):
            print(n,7*n,gap(n),8*n)
    print('All exact checks passed.')
