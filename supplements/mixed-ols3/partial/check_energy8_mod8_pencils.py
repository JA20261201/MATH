#!/usr/bin/env python3
"""Exact modulo-8 54-by-81 pencil check for two unsigned eight-contact orbit reps.
One fixed triple of physical axes suffices for both representatives; test all 512 signs.
No numerical rank oracle, network or API. Not a Lean certificate."""
from itertools import product
from collections import Counter
import sys

CELLS=list(product(range(3),repeat=4))
REP=(7,11,21,27,34,40,53)
CODE=[27*i+9*j+3*((i+j)%3)+(2*i+j)%3 for i in range(3) for j in range(3)]
D=(1,2,3)
PAIRS=((1,2),(2,3),(1,3))

def pencil(support,signs):
    A=[[0]*81 for _ in range(54)]
    for k,P in enumerate(PAIRS):
        other=[i for i in range(4) if i not in P]
        z=next(i for i in D if i not in P)
        for cell,sign in zip(support,signs):
            w=CELLS[cell]
            for t in range(3):
                u,v,h=[t if i==z else w[i] for i in D]
                r=9*u+3*v+h
                c=27*k+3*(3*w[other[0]]+w[other[1]])+t
                if k==0:A[r][c]-=sign;A[r+27][c]-=sign
                elif k==1:A[r][c]+=sign
                else:A[r+27][c]+=sign
    return A
def smith_count(A):
    """Number of nonzero Smith factors modulo 8, exact over Z/8Z."""
    A=[[x&7 for x in row] for row in A]
    q=8;k=0;n=len(A);m=len(A[0])
    while k<n and k<m and q>1:
        pivot=next(((i,j) for i in range(k,n) for j in range(k,m) if A[i][j]&1),None)
        if pivot is None:
            q//=2
            for i in range(k,n):
                for j in range(k,m):A[i][j]//=2
            continue
        i,j=pivot;A[k],A[i]=A[i],A[k]
        for row in A:row[k],row[j]=row[j],row[k]
        u=A[k][k]
        for i in range(k+1,n):
            c=A[i][k]*u&(q-1)
            if c:
                for j in range(k+1,m):A[i][j]=(A[i][j]-c*A[k][j])&(q-1)
        k+=1
    return k
def main():
    for rep in ((7,11,21,27,34,38,40,53),(3,17,34,36,39,40,50,67)):
        hist=Counter()
        T=pencil(CODE,[2]*9)
        for sig in product((1,-1),repeat=8):
            R=pencil(rep,sig)
            M=[[a+b for a,b in zip(r,t)] for r,t in zip(R,T)]
            k=smith_count(M)
            assert k>=49,(rep,sig,k)
            hist[k]+=1
        print(rep,dict(hist))
if __name__=='__main__':main()

