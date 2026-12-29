#!/usr/bin/env python3
"""Exact integer check of the family; written proof covers every t >= 0."""
from itertools import permutations, combinations
from math import gcd
from functools import reduce

A0 = [[0,0,0,-1],[0,0,0,-1],[-1,0,-2,-4],[-1,-1,-4,-9]]
v = [1,1,5,11]

def det(A):
    n=len(A)
    return sum(((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))) * prod(A[i][p[i]] for i in range(n)) for p in permutations(range(n)))

def prod(seq):
    val=1
    for x in seq:val*=x
    return val

def minors(A,k):
    for i in combinations(range(len(A)),k):
        for j in combinations(range(len(A)),k):
            yield det([[A[a][b] for b in j] for a in i])

for t in list(range(128))+[1000,10**6,10**12]:
    d=11+148*t
    A=[[A0[i][j]-t*v[i]*v[j] for j in range(4)] for i in range(4)]
    C=[[A[i][j]+d*(i==j) for j in range(4)] for i in range(4)]
    assert sum(a*a for row in A for a in row)==d*d+1
    assert [sum(a*b for a,b in zip(row,v)) for row in A]==[-d*x for x in v]
    assert det(A)==det(C)==0 and reduce(gcd,minors(A,3),0)==reduce(gcd,minors(C,3),0)==1
    for x in [-2,-1,0,1,2]:
        assert det([[(x if i==j else 0)-A[i][j] for j in range(4)] for i in range(4)])==x**3*(x+d)
print('131 exact family cases: rank A=rank C=3, rank-budget deficit=1, T=1')
