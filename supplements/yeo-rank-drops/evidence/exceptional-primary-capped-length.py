#!/usr/bin/env python3
"""Exact finite controls for capped exceptional-primary loss; not an exhaustive proof."""
from itertools import combinations, product
from math import gcd
from random import Random
def det(a):
    n=len(a)
    if not n:return 1
    if n==1:return a[0][0]
    if n==2:return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return sum((-1)**j*a[0][j]*det([r[:j]+r[j+1:] for r in a[1:]]) for j in range(n) if a[0][j])
def smith_bits(a):
    n=len(a); d0=1; out=[]
    for k in range(1,n+1):
        s=tuple(combinations(range(n),k)); g=0
        for ii,jj in product(s,repeat=2):
            v=abs(det([[a[i][j] for j in jj] for i in ii]))
            g=gcd(g,v)
            if g==d0:break
        if not g:return out+[None]*(n-len(out))
        assert g%d0==0
        f=g//d0
        out.append((f & -f).bit_length()-1)
        d0=g
    return out
def L(vals,b,q): return sum(q if v is None else min(q,max(v-b,0)) for v in vals)
def mat(B,Y,D):
    return [r+y for r,y in zip(B,Y)]+[[0]*len(B)+r for r in D]
def conjugate(C):
    # Unimodular ambient shear S = I+e_(n-1),0, S^-1=I-e_(n-1),0.
    H=[r[:] for r in C]
    H[-1]=[x+y for x,y in zip(H[-1],H[0])]
    for row in H: row[0]-=row[-1]
    return H
def main():
    gen=Random(20261225); matrices=checks=exact=defective=active=naivefail=0
    for t in range(1200):
        a=1+t%3;r=1+(t//3)%2
        B=[[gen.choice([0,1,-2,4,-8,32,2**35]) if i<j else 0 for j in range(a)] for i in range(a)]
        D=[[gen.choice([1,2,4,8,32,2**35]) if i==j else gen.choice([0,1,-2,3]) if i<j else 0 for j in range(r)] for i in range(r)]
        Y=[[gen.choice([-2,-1,0,1,2,4,2**34]) for j in range(r)]for i in range(a)]
        C=mat(B,Y,D); bvals=smith_bits(B); dvals=smith_bits(D); vals=smith_bits(C)
        if t%17==0: assert vals==smith_bits(conjugate(C))
        g=bvals.count(None); assert vals.count(None)==g
        matrices+=1; defective+=(a!=g)
        for b,q in [(1,2),(2,4),(2,32),(2,33),(3,10)]:
            eta=sum(min(q,v) for v in bvals if v is not None)
            lhs=L(vals,b,q); rhs=q*g+L(dvals,b,q)+eta
            assert lhs<=rhs<=q*a+L(dvals,b,q)
            gain=q*(a-g)-eta
            checks+=1; exact+=(lhs==rhs); active+=(gain>0)
            naivefail+=(lhs>q*g+L(dvals,b,q)+sum(min(q,max(0,v-b))for v in bvals if v is not None))
    assert active and naivefail
    print(f'matrices={matrices}; defective={defective}; capped comparisons={checks}; equality={exact}; strict credit={active}; naive intrinsic-tail failures={naivefail}')
if __name__=='__main__':main()
