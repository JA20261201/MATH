#!/usr/bin/env python3
"""Reproduce the four-slot separation certificate. Python >= 3.8, stdlib only.

All fields used in elimination below are *prime* fields.  The large minor is
separately evaluated over Z with exact divisions (Bareiss), never by rounding.
"""
from itertools import combinations, product

# Rows are ordered ab=00,01,...,22; the nine entries run over cd lexically.
T = (
    (0,1,0, -1,1,0, 1,-1,0),
    (0,1,-1, 1,0,0, -1,1,0),
    (0,0,0, 0,0,0, -1,1,0),
    (-1,1,-1, -1,0,0, 1,0,0),
    (0,1,0, -1,1,0, 1,-1,0),
    (1,-1,0, -1,1,0, -1,0,1),
    (1,0,0, 1,-1,0, -1,1,0),
    (1,-1,0, -1,1,0, -1,-1,1),
    (1,-1,0, -1,1,0, -1,-1,1),
)
# Unimodular 7x7 charts for 12, 13, 14, 23, 24, 34, in lexical order.
CHARTS = (
    ([1,2,3,4,5,6,8], [0,1,2,4,6,7,8]),
    ([0,1,3,5,6,7,8], [1,2,3,5,6,7,8]),
    ([0,2,4,5,6,7,8], [0,2,3,4,5,7,8]),
    ([0,2,3,4,5,7,8], [0,2,4,5,6,7,8]),
    ([1,2,3,5,6,7,8], [0,1,3,5,6,7,8]),
    ([0,1,2,4,6,7,8], [1,2,3,4,5,6,8]),
)
SLOTS = (0, 1, 2, 3)
PAIRS = list(combinations(SLOTS, 2))
TRIPLES = list(combinations(SLOTS, 3))


def tr(A):
    return list(map(list, zip(*A)))


def sub(A, I, J):
    return [[A[i][j] for j in J] for i in I]


def echelon(A, p):
    b = [[x % p for x in row] for row in A]
    piv = []
    for j in range(len(b[0])):
        k = len(piv)
        if k == len(b):
            break
        h = next((i for i in range(k, len(b)) if b[i][j]), None)
        if h is None:
            continue
        b[k], b[h] = b[h], b[k]
        u = pow(b[k][j], -1, p)
        b[k] = [v*u % p for v in b[k]]
        for i, row in enumerate(b):
            if i != k and row[j]:
                v = row[j]
                b[i] = [(x-v*y) % p for x, y in zip(row, b[k])]
        piv.append(j)
    return b, piv


def nullspace(A, p):
    b, piv = echelon(A, p)
    n = len(A[0])
    out = []
    for j in range(n):
        if j not in piv:
            row = [0]*n
            row[j] = 1
            for k, i in enumerate(piv):
                row[i] = (-b[k][j]) % p
            out.append(row)
    return out


def det(M):
    a = [row[:] for row in M]
    sign, prev, n = 1, 1, len(a)
    for j in range(n-1):
        k = next((i for i in range(j, n) if a[i][j]), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            sign = -sign
        w = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                a[i][k], remainder = divmod(w*a[i][k]-a[i][j]*a[j][k],
                                              prev)
                assert remainder == 0
        prev = w
    return sign*a[-1][-1]


def split(x, S):
    return tuple(x[i] for i in S)


def index(x):
    k = 0
    for j in x:
        k = k*3+j
    return k


def flatten(pair):
    other = tuple(i for i in SLOTS if i not in pair)
    a = [[0]*9 for _ in range(9)]
    for x in product(range(3), repeat=4):
        a[index(split(x, pair))][index(split(x, other))] = (
            T[3*x[0]+x[1]][3*x[2]+x[3]])
    return a


def incidence(forms, slots):
    """Annihilating pair equation, tensored with unused coordinate covectors."""
    xs = list(product(range(3), repeat=len(slots)))
    result = []
    for pair, U in zip(PAIRS, forms):
        if not all(i in slots for i in pair):
            continue
        ij = tuple(slots.index(i) for i in pair)
        rest = tuple(i for i in range(len(slots)) if i not in ij)
        for u in U:
            for y in product(range(3), repeat=len(rest)):
                result.append([u[index(split(x, ij))] if split(x, rest) == y
                               else 0 for x in xs])
    return result


def dimensions(mats, p):
    Eperp = [nullspace(tr(a), p) for a in mats]
    r = [9-len(f) for f in Eperp]
    spaces = TRIPLES + [SLOTS]
    dims = [3**len(S)-len(echelon(incidence(Eperp, S), p)[1]) for S in spaces]
    return r, dims


def pivot_matrix(A, p, size=None):
    J = echelon(A, p)[1][:size]
    I = echelon(tr(sub(A, range(len(A)), J)), p)[1]
    assert len(I) == len(J) and (size is None or len(I) == size)
    return I, J


def integer_forms(a, chart):
    I, J = chart
    d = det(sub(a, I, J))
    assert d == 1
    forms = []
    for b in range(9):
        if b in I:
            continue
        v = [0]*9
        v[b] = d
        for k, i in enumerate(I):
            rows = I[:]
            rows[k] = b
            v[i] = -det(sub(a, rows, J))
        # Each form has +1 at its free row and 0 at the other free row.
        assert all(sum(x*y for x,y in zip(v,col)) == 0 for col in tr(a))
        forms.append(v)
    assert len(forms) == 2 and d
    return d, forms


def main():
    mats = [flatten(ij) for ij in PAIRS]
    cases = {2:(9,11,9,9,3), 3:(9,9,11,11,4),
             5:(9,9,9,9,1), 7:(9,9,9,9,1)}
    for p, expected in cases.items():
        r,dims = dimensions(mats, p)
        assert r == [7]*6 and tuple(dims) == expected
        print(f"F_{p}: pair ranks {r}, triple dims {dims[:4]}, four-slot {dims[4]}")
    d, forms = zip(*(integer_forms(a, chart) for a, chart in zip(mats,CHARTS)))
    assert tuple(d) == (1,)*6
    H = incidence(forms,SLOTS)
    assert (len(H), len(H[0])) == (108,81)
    determinants = []
    for p in (2,3):
        # Modular pivots only SELECT indices; each determinant is checked over Z.
        I,J = pivot_matrix(H,p,75)
        determinants.append(det(sub(H,I,J)))
        print(f"75-minor M{p}: rows {I}, cols {J}, determinant {determinants[-1]}")
    assert determinants == [1215, -64]
    assert determinants[0] + 19*determinants[1] == -1
    print("six unimodular chart determinants +1; M2 + 19*M3 = -1")
    print("PASS: finite certificates. See the written proof for all lifts.")

if __name__ == "__main__":
    main()
