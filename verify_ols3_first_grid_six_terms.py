#!/usr/bin/env python3
"""Exact rational reproduction of the first-grid six-term witness."""
from fractions import Fraction as F
from itertools import product
from math import prod


if not __debug__:
    raise SystemExit("Verification requires Python without -O/-OO; assertions are disabled.")

def rank(rows):
    rows = [list(map(F, row)) for row in rows]
    i = 0
    for j in range(len(rows[0])):
        pivot = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        for k in range(i+1, len(rows)):
            a = rows[k][j] / rows[i][j]
            rows[k] = [x-a*y for x, y in zip(rows[k], rows[i])]
        i += 1
        if i == len(rows):
            break
    return i


def flatten(A, pair):
    other = [i for i in range(4) if i not in pair]
    M = [[F(0)]*9 for _ in range(9)]
    for p, v in A.items():
        r = 3*p[pair[0]]+p[pair[1]]
        c = 3*p[other[0]]+p[other[1]]
        M[r][c] = v
    return M


I = list(product(range(3), repeat=4))
e = [[F(i == j) for i in range(3)] for j in range(3)]
u = [F(0), F(1), F(1, 2)]
w = [a-b for a, b in zip(e[0], u)]


def slices(j, k, l):
    return [int(k == (i+j)%3 and l == (i+2*j)%3) for i in range(3)]


T, A = {}, {}
D = {}
for p in I:
    i, j, k, l = p
    t0, t1, t2 = slices(j, k, l)
    center = int(j == k == l == 0)
    V = t1+2*t2+8*center
    T[p] = (t0, t1, t2)[i]
    A[p] = (t0-center, V, F(V, 2))[i]
    B = (0, t2+4*center, 2*center)[i]
    D[p] = 2*(A[p]-T[p]-2*B)
    assert (2*A[p]).denominator == D[p].denominator == 1

parts = [(F(1), w, e[j], e[j], e[-j%3]) for j in (1, 2)]
d0 = [F(1), F(2), F(2)]
d1 = [F(1, 2), F(1), F(1)]
forms = [(F(5), [F(i == j)-F(2, 5) for i in range(3)]) for j in range(3)]
forms.append((F(14, 25), [F(1)]*3))
for c, h in forms:
    parts.append((
        c, u, [h[j]/d0[j] for j in range(3)],
        [h[(k-1)%3]/d1[k] for k in range(3)],
        [h[(-l+1)%3]/d1[-l%3] for l in range(3)],
    ))

assert len(parts) == 6
for p in I:
    got = sum(c*prod(v[n] for v,n in zip(vecs,p)) for c,*vecs in parts)
    assert got == A[p], (p, got, A[p])
assert sum(x*x for x in D.values()) == 7
assert [rank(flatten(T,(0,k))) for k in (1,2,3)] == [9,9,9]
assert [rank(flatten(A,(0,k))) for k in (1,2,3)] == [5,5,5]

# The output basis of the (i,j) | (k,l') flattening.
W = [[0]*9 for _ in range(5)]
W[0][4] = W[1][8] = 1
for j in range(3):
    a,b=(j+1)%3,(j-1)%3
    W[2+j][3*a+b],W[2+j][3*b+a]=1,2
W[2][0]=8
reindexed = {(i,j,k,(-l)%3):v for (i,j,k,l),v in A.items()}
cols = flatten(reindexed,(0,1))
assert rank(W) == rank(W+cols) == 5
print('81/81 coefficients, six rational terms, squared scaled error 7;')
print('3 balanced flattenings have rank 5; output subspace matches the note.')
