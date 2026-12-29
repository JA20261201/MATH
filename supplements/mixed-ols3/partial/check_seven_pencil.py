#!/usr/bin/env python3
"""Exact arbitrary-precision integer row/column certificates. Python stdlib only.
The proof's 72 supports form a single unsigned symmetry orbit; this program
examines every sign pattern of its stated representative. One fixed pencil is
enough. Its output is not a Lean certificate or a human peer review."""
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
def reduce_pair(A,B):
    # Perform unimodular Gaussian elimination simultaneously on A=K(R), B=K(T).
    # Only ±1 pivots are used. No finite-field or numerical rank oracle.
    for k in range(54):
        pivot=next(((u,v) for u in range(k,54) for v in range(k,81)
                    if abs(A[u][v])==1),None)
        if not pivot:break
        x,y=pivot
        for M in (A,B):
            M[k],M[x]=M[x],M[k]
            for row in M:row[k],row[y]=row[y],row[k]
        unit=A[k][k]
        for i in range(k+1,54):
            s=-A[i][k]*unit
            if s:
                for M in (A,B):
                    M[i]=[a+s*b for a,b in zip(M[i],M[k])]
        for j in range(k+1,81):
            s=-A[k][j]*unit
            if s:
                for M in (A,B):
                    for row in M:row[j]+=s*row[k]
    else:k=54
    # Check that all non-pivot entries, not just the bottom-right block, are zero.
    assert all(a==0 if i!=j or i>=k else abs(a)==1
               for i,row in enumerate(A) for j,a in enumerate(row))
    witness=next(((i,j,B[i][j]) for i in range(k,54) for j in range(k,81)
                  if abs(B[i][j])==1),None)
    return k,witness
def main():
    for rep in ((7,11,21,27,40,53),REP):
        result=Counter()
        for mask in range(1<<len(rep)):
            sig=[1 if mask>>i&1 else -1 for i in range(len(rep))]
            k,w=reduce_pair(pencil(rep,sig),pencil(CODE,(1,)*9))
            assert k==48 and w is not None,(mask,k,w)
            result[k,abs(w[2])]+=1
            if '--certs' in sys.argv:print(len(rep),mask,sig,k,w)
        print(len(rep),"contacts: exact integer elimination (pivot count, absolute tangent unit):",dict(result))
if __name__=='__main__':main()

