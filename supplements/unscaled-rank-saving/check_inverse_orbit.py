#!/usr/bin/env python3
"""Exact fixtures for Inverse-Orbit-Cyclic-Certificate.md (no external packages)."""
from fractions import Fraction as F
from itertools import combinations


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def col(a, j):
    return [row[j] for row in a]


def mat(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def det(a):
    if not a:
        return 1
    d = len(a)
    return sum((-1)**j * a[0][j] * det([r[:j]+r[j+1:] for r in a[1:]])
               for j in range(d))


def inverse(a):
    d = len(a)
    t = det(a)
    assert t
    return [[F((-1)**(i+j)*det(mat(a,[u for u in range(d) if u != j],
                                      [v for v in range(d) if v != i])),t)
             for j in range(d)] for i in range(d)]


def assert_jacobi2(a):
    d = len(a)
    ai = inverse(a)
    pairs = list(combinations(range(d), 2))
    for ii in pairs:
        for jj in pairs:
            jc = [j for j in range(d) if j not in jj]
            ic = [i for i in range(d) if i not in ii]
            assert det(mat(ai,ii,jj))*det(a) == (-1)**(sum(ii)+sum(jj))*det(mat(a,jc,ic))
    return len(pairs)**2


def run():
    tests = 0
    for d in range(2, 6):
        # N e_j=e_(j-1); a nonlinear-in-N deformation still fits the height.
        errors = [[] for _ in range(d)]
        for n in range(1, d+4):
            a = [[(2 if i==j else n if j==i+1 else 2*n-1 if j==i+2 else 0)
                  for j in range(d)] for i in range(d)]
            y = col(inverse(a),d-1)[::-1]
            assert det(a)==2**d
            tests += assert_jacobi2(a)
            # Non-unit mu=2 and a2=2n-1 exercise the scalar normalization.
            for j in range(d):
                errors[j].append(y[j]-F((-n)**j,2**(j+1)))
            basis = [[int(i==d-1)] for i in range(d)]
            v = basis
            for _ in range(1,d):
                v = mul(a,v)
                basis = [r+s for r,s in zip(basis,v)]
            assert det(basis) != 0
        for j, values in enumerate(errors):
            for _ in range(j):
                values = [b-a for a,b in zip(values,values[1:])]
            assert values and all(z==0 for z in values)
        for n in (1,2,7):
            split = [[int(i==j)+n*int(j==i+1 and j<d-1)
                      for j in range(d)] for i in range(d)]
            y = col(inverse(split),d-2)
            assert y[-1]==0 and y[:-1]==[(-n)**(d-2-j) for j in range(d-1)]
    a = [[0,0,1],[1,0,1],[0,1,0]]  # X^3 = X+1
    assert det(a)==1
    assert mul(mul(a,a),a)==[[a[i][j]+int(i==j) for j in range(3)] for i in range(3)]
    # Invertible integral C_k=A^(-k); their inverse orbit is A^k e_1.
    p, q, ai = eye(3), eye(3), inverse(a)
    for k in range(1,9):
        p, q = mul(p,a), mul(q,ai)
        assert mul(p,q)==eye(3) and det(q)==1
        assert all(v.denominator==1 for row in q for v in row)
        tests += assert_jacobi2(q)
    tests += assert_jacobi2([[F(1,2),F(1,3),1],[1,-2,0],[2,0,1]])
    print(f"PASS: {tests} exact complementary-minor identities, cyclic and split controls,"
          " weighted inverse jets, and cubic companion identities.")


if __name__ == "__main__":
    run()
