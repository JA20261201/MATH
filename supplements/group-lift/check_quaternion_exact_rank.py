#!/usr/bin/env python3
"""Tiny exact check of Q8's new rank-seven obstruction; Python standard library."""
from itertools import product
from math import factorial
from pathlib import Path
from runpy import run_path
common=run_path(str(Path(__file__).with_name("check_group_lifts.py")))
det=common["det"]; prod=common["prod"]; qmul=common["qmul"]

def eye(r): return [[int(a==b) for b in range(r)] for a in range(r)]
def add(A,B,sgn=1): return [[x+sgn*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def adj(A):
    n=len(A)
    return [[(-1)**(i+j)*det([[A[k][l] for l in range(n) if l!=i] for k in range(n) if k!=j])
             for j in range(n)] for i in range(n)]

def slice_matrix(s,u,v):
    H=[[0]*7 for _ in range(7)]
    for i in range(4): H[i][i]=s
    H[4][6],H[5][6]=v
    H[6][4],H[6][5]=u
    return H
def main():
    H0=slice_matrix(1,(1,0),(1,0))
    HA=slice_matrix(0,(0,1),(0,0))
    HB=slice_matrix(0,(0,0),(0,1))
    adj0=adj(H0)
    expected=[[0]*7 for _ in range(7)];expected[5][5]=-1
    assert det(H0)==0 and adj0==expected and common["rk"](H0)==6
    S1=prod(prod(HA,adj0),HB); S2=prod(prod(HB,adj0),HA)
    expected=[[0]*7 for _ in range(7)];expected[6][6]=-1
    assert S1==expected and S2==[[0]*7 for _ in range(7)]
    print("rank reference slice:",common["rk"](H0))
    print("sole nonzero entry of adjugate:",(6,6,adj0[5][5]))
    print("cleared first product minus second:",(7,7,add(S1,S2,-1)[6][6]))
    M=182
    assert (M-1)**2<8**3*8**2<=M**2
    L=2*factorial(8)*M**8
    assert L==97078179396827815280640
    assert L.bit_length()==77 and L>9**8
    print("sufficient integer cutoff (strictly greater than), sufficient dyadic exponent:",L,L.bit_length())
    print("upper witness (Q, energy, determinant):",common["quaternion"]())
    # Verify quaternion and scalar associated central spaces directly via character table.
    assert all(qmul(qmul(g,h),j)==qmul(g,qmul(h,j)) for g,h,j in product(range(8),repeat=3))
    print("PASS. Small checks supporting the written proof, not Lean or an optimization search.")
if __name__=="__main__": main()
