#!/usr/bin/env python3
"""Check explicit exact-matrix data of the incompatible rank-five example."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Verification requires Python without -O/-OO; assertions are disabled.")

resid = {(0,0,0,1),(0,0,0,2),(0,1,2,0),(0,2,1,1),(2,0,1,1),(2,2,0,2)}
code = [(i,j,(i+j)%3,(i+2*j)%3) for i,j in product(range(3), repeat=2)]
P = [(i,j) for i,j in product(range(9), repeat=2)]


def rank(M, p=0):
    C = [[v%2 if p else F(v) for v in r] for r in M]
    k = 0
    for j in range(len(C[0])):
        a = next((i for i in range(k,len(C)) if C[i][j]), None)
        if a is None:
            continue
        C[k],C[a] = C[a],C[k]
        for i in range(k+1,len(C)):
            if C[i][j]:
                if p:
                    C[i] = [(a+b)%2 for a,b in zip(C[i],C[k])]
                else:
                    m = C[i][j]/C[k][j]
                    C[i] = [a-m*b for a,b in zip(C[i],C[k])]
        k += 1
        if k == len(C):
            break
    return k


def word(i,j,k):
    return tuple((code[i] if a in (0,k) else code[j])[a] for a in range(4))


for cut,d,t in [(1,4,0),(2,5,1),(3,5,1)]:
    M = [[int(word(i,j,cut) in resid) for j in range(9)] for i in range(9)]
    M2 = [[sum(M[i][k]*M[k][j] for k in range(9)) for j in range(9)] for i in range(9)]
    for p in [0,2]:
        assert rank(M,p) == d and rank(M2,p) == t
    if cut <= 2:
        a,b,invcol = (4,1,4) if cut==1 else (3,1,2)
        assert all(M[a][i] == M[i][b] == 0 for i in range(9))
        assert [M[i][invcol] for i in range(9)] == [int(i==b) for i in range(9)]
        e = [int(i==a) for i in range(9)]
        assert rank(M+[e]) == d and rank(M+[e],2) == d
        assert word(a,b,cut) == (1,1,1,2)
        print('cut %d: B_1112 = %d (mod 2)' % (cut, int(a==invcol)))
print('ranks and the incompatible shared coefficient checked exactly.')
