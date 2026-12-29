#!/usr/bin/env python3
"""Exact finite controls for Cycle20-Jordan-Height.md; no external packages."""
from itertools import combinations
from math import gcd


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def power(a, k):
    b = eye(len(a))
    for _ in range(k):
        b = mul(b, a)
    return b


def shift(a, d):
    return [[x + d*(i == j) for j, x in enumerate(row)] for i, row in enumerate(a)]


def norm2(a):
    return sum(x*x for row in a for x in row)


def det(a):
    """Bareiss elimination with row swaps, all divisions exact."""
    a = [row[:] for row in a]
    n, sign, prev = len(a), 1, 1
    if not n:
        return 1
    for k in range(n-1):
        p = next((i for i in range(k, n) if a[i][k]), n)
        if p == n:
            return 0
        if p != k:
            a[p], a[k] = a[k], a[p]
            sign = -sign
        z = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                val = z*a[i][j] - a[i][k]*a[k][j]
                assert val % prev == 0
                a[i][j] = val // prev
        prev = z
    return sign*a[-1][-1]


def content_rank_minors(a, r):
    sub = list(combinations(range(len(a)), r))
    return gcd(*(det([[a[i][j] for j in jj] for i in ii]) for ii in sub for jj in sub))


# Non-coordinate rank-budget counterexample: nilpotent length 3 (t=2).
a0 = [[0,0,0,-1],[0,0,0,-1],[-1,0,-2,-4],[-1,-1,-4,-9]]
v = [1,1,5,11]
parameters = [0, 1, 2, 3, 7, 20, 10**6]
for k in parameters:
    d = 11 + 148*k
    a = [[a0[i][j]-k*v[i]*v[j] for j in range(4)] for i in range(4)]
    c = shift(a, d)
    assert norm2(a) == d*d+1 and det(c) == det(a) == 0
    assert content_rank_minors(c,3) == content_rank_minors(a,3) == 1
    a2, a3 = power(a,2), power(a,3)
    end = mul(a2,c)
    assert norm2(mul(a3,c)) == 0 and norm2(end) > 0
    assert 4*norm2(end) <= d*d
    g = d**3 // gcd(d**3, *(abs(x) for row in a3 for x in row))
    assert g == d**3 and d**2 % g != 0
    if k == 0:
        assert end == [[-2,2,0,0],[-2,2,0,0],[1,-1,0,0],[0,0,0,0]]
        assert norm2(end) == 18

# At equality t=R a unit superdiagonal makes the endpoint integral with norm 1.
cases = 0
for d in [2,4,6,11,15]:
    for t in range(1,6):
        for b in [0,1]:
            n = t+2+b             # one shifted eigendirection; b simple zeros
            a = [[0]*n for _ in range(n)]
            a[0][0] = -d
            for i in range(1,t+1):
                a[i][i+1] = 1
            c = shift(a,d)
            assert norm2(a) == d*d+t
            assert norm2(mul(power(a,t),c)) == d*d
            assert norm2(mul(power(a,t+1),c)) == 0
            assert det(c) == 0 and content_rank_minors(c,n-1) == d**(n-1)
            cases += 1

print(f"{len(parameters)} noncoordinate cases and {cases} threshold controls passed (exact integers).")
