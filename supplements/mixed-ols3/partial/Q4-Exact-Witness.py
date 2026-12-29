#!/usr/bin/env python3
"""Six ordinary integral rank-one products for ternary OLS3 at Q=4.
Each F[t] lists four factor vectors in axis order (i,j,k,l).
Only Python standard library; no search/factor integrality assumption in lower bound.
"""
from fractions import Fraction
from itertools import permutations, product
from math import prod

F=(
 ((4,1,2),(4,1,2),(4,6,1),(6,5,5)),
 ((4,1,2),(4,2,1),(1,1,3),(0,2,1)),
 ((4,2,1),(4,2,1),(4,1,6),(6,3,3)),
 ((4,6,1),(1,3,7),(4,2,1),(0,2,5)),
 ((6,1,5),(2,1,1),(2,1,3),(4,0,3)),
 ((1,1,1),(4,1,6),(4,1,2),(0,2,5)),
)
RESIDUAL=((0,-2),(14,-1),(43,1),(47,-1),(62,-1),(76,-1))
W=tuple(product(range(3),repeat=4))
T=tuple(int(k==(i+j)%3 and l==(2*i+j)%3) for i,j,k,l in W)

def eval_cp(f):
    return [sum(prod(v[ix] for ix,v in zip(w,term)) for term in f) for w in W]
def exact_rank(a):
    b=[list(map(Fraction,row)) for row in a];r=0
    for j in range(len(b[0])):
        k=next((i for i in range(r,len(b)) if b[i][j]),None)
        if k is None:continue
        b[r],b[k]=b[k],b[r]
        for i in range(r+1,len(b)):
            v=b[i][j]/b[r][j];b[i]=[x-v*y for x,y in zip(b[i],b[r])]
        r+=1
        if r==len(b):break
    return r
def allcuts(x):
    mats=[]
    for j in (1,2,3):
        k,l=[v for v in (1,2,3) if v!=j];m=[[0]*9 for _ in range(9)]
        for w,z in zip(W,x):m[3*w[0]+w[j]][3*w[k]+w[l]]=z
        mats.append(m)
    return mats
def det(a):
    n=len(a);s=0
    for p in permutations(range(n)):
        neg=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2
        s+=(-1)**neg*prod(a[i][p[i]] for i in range(n))
    return s
def crt(a,b,n,u):
    if u==1:return a
    return a+n*(((b-a)*pow(n,-1,u))%u)
def lift_odd(u):
    eps=1 if u%4==1 else -1
    out=[]
    for term,(site,r) in zip(F,RESIDUAL):
        x=W[site]
        # epsilon*the witness modulo 8, epsilon*R modulo u.
        v=[[crt((eps if a==0 else 1)*c,
                int(x[a]==v)*(eps*r if a==0 else 1),8,u)
             for v,c in enumerate(factor)] for a,factor in enumerate(term)]
        out.append(v)
    S={idx:eps*v for idx,v in RESIDUAL}
    X=eval_cp(out)
    assert sum(v*v for v in S.values())==9
    assert all((z-2*u*t-S.get(i,0))%(8*u)==0 for i,(z,t) in enumerate(zip(X,T)))
    return out
def main():
    S=dict(RESIDUAL);X=eval_cp(F)
    assert len(X)==81 and len(F)==6 and len(S)==6
    assert sum(v*v for v in S.values())==9
    B=[]
    for i,(z,t) in enumerate(zip(X,T)):
        b,r=divmod(z-2*t-S.get(i,0),8);assert r==0; B.append(b)
    mats=allcuts(X);rks=[exact_rank(m) for m in mats]
    d=det([row[:6] for row in mats[0][:6]])
    assert d==-15590227968 and rks==[6,6,6]
    print("integer product terms",len(F),"; checked 81/81 congruences mod 8; energy 9; balanced ranks",rks)
    print("first cut, first six rows and columns, determinant",d)
    for u in range(1,32,2):lift_odd(u)
    print("CRT witness replay: 16 odd multipliers u=1,3,...,31 at d=2u,Q=4")
if __name__=="__main__":main()
