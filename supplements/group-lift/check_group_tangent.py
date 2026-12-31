#!/usr/bin/env python3
"""Exact finite sanity checks for the effective strict-quarter proof, stdlib only."""
from pathlib import Path
from runpy import run_path
from itertools import product,permutations
from math import factorial,isqrt
from random import Random
m=run_path(str(Path(__file__).with_name("check_group_lifts.py")));det=m['det'];mul=m['prod']

def eye(r):
    return [[int(i==j) for j in range(r)] for i in range(r)]
def mat(r,c,term):
    return [[term(i,j) for j in range(c)] for i in range(r)]
def add(A,B,sgn=1):
    return [[x+sgn*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def adj(A):
    n=len(A); return mat(n,n,lambda i,j: (-1)**(i+j)*det(
        [[A[a][b] for b in range(n) if b!=i] for a in range(n) if a!=j]))
def H(ell,Y,Z):
    r=len(Y); return mul(mat(r,r,lambda a,b:Y[a][b]*ell[b]),list(zip(*Z)))
def tangent_rank_checks(n,r):
    count=0;inside=0;outside=0
    for pos in product(range(n),repeat=3):
        forbidden=not any(pos[i]==pos[j]<r for i,j in ((0,1),(1,2),(0,2)))
        if not forbidden: continue
        count+=1
        if any(i>=r for i in pos):
            slot=next(i for i in range(3) if pos[i]>=r)
            a,b,c=pos[slot],pos[(slot+1)%3],pos[(slot+2)%3]
            rows=[(j,j) for j in range(r)]+[(b,c)];cols=list(range(r))+[a]
            def test(perturb):
                return det([[int(ii==jj==kk and ii<r)+int(perturb and (ii,jj,kk)==(a,b,c))
                              for ii in cols] for jj,kk in rows])
            assert test(False)==0 and abs(test(True))==1;outside+=1
        else:
            a,b,c=pos
            def at(s):
                Ha=mat(r,r,lambda i,j:int(i==j==a)+s*int((i,j)==(b,c)))
                Hb=mat(r,r,lambda i,j:int(i==j==b))
                H0=mat(r,r,lambda i,j:int(i==j)+s*int((i,j)==(b,c)))
                # Here H0=I+s E_bc and b!=c gives the exact adjugate I-s E_bc.
                return add(mul(mul(Ha,adj(H0)),Hb),mul(mul(Hb,adj(H0)),Ha),-1)[b][c]
            # For this single-axis perturbation the selected entry is exactly -s.
            assert at(0)==0 and at(1)==-1 and at(-2)==2;inside+=1
    assert count==n**3-r*(3*n-2)
    return dict(total=count,external=outside,internal=inside)

def check_commutation():
    R=Random(441);tries=0
    for r in (2,3,4):
        for _ in range(80):
            Y=mat(r,r,lambda i,j:R.randrange(-2,3));Z=mat(r,r,lambda i,j:R.randrange(-2,3))
            a,b,q=[[R.randrange(-2,3) for j in range(r)] for i in range(3)]
            if _%3==0:q[0]=0 # intentionally include singular reference
            Ha,Hb,H0=H(a,Y,Z),H(b,Y,Z),H(q,Y,Z)
            assert mul(mul(Ha,adj(H0)),Hb)==mul(mul(Hb,adj(H0)),Ha)
            tries+=1
    return tries

def cutoff(n,C): # C nonnegative integer
    h=3*(n//4)+1
    M=max(n*n,isqrt(n**3*C*C-1)+1 if C else 0)
    B=2*h*factorial(h)*M**h
    q=B.bit_length()
    return M,B,q
if __name__=="__main__":
    print("Strassen identities including singular compressions:",check_commutation())
    print("Forbidden tangent coordinates n=4,r=3:",tangent_rank_checks(4,3))
    print("Forbidden tangent coordinates n=8,r=6:",tangent_rank_checks(8,6))
    for n,C in ((4,4),(4,8),(8,8)):
        M,B,q=cutoff(n,C)
        print("n,C,M, first dyadic q strictly above 2*h*h!*M^h:",n,C,M,q)
    assert cutoff(4,8)[2]==32
    print("PASS. These are implementation and coordinate checks, not a formal proof.")
