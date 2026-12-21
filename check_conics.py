#!/usr/bin/env python3
"""Exact finite checks for Conics and two-error tensor rank. Python 3.9+.
No search over integer corrections and no claim of proof by enumeration.
"""
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
from collections import Counter

if not __debug__:
    raise RuntimeError("Run Python without -O to enable all checks.")


def eliminate(matrix):
    """Return determinant and inverse for an invertible square matrix."""
    n = len(matrix)
    m = [[F(v) for v in row]+[F(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    det = F(1)
    for i in range(n):
        k = next(j for j in range(i, n) if m[j][i])
        if k != i:
            m[k], m[i] = m[i], m[k]
            det *= -1
        pivot = m[i][i]
        det *= pivot
        m[i] = [v/pivot for v in m[i]]
        for j in range(n):
            if j != i and m[j][i]:
                m[j] = [u-m[j][i]*v for u, v in zip(m[j], m[i])]
    return det, [row[n:] for row in m]


def wedge(i, j, u, v):
    return int((i, j) == (u, v)) - int((i, j) == (v, u))


def target(a, b, c):
    return [[[wedge(i, j, 0, k+1)+h*wedge(i, j, l, r)
              for j in range(4)] for i in range(4)]
            for k, (h, l, r) in enumerate(((a, 2, 3), (b, 3, 1), (c, 1, 2)))]


def four(a, b, c):
    return [
        ((1, 0, 0, 0), (0, 1, 0, 0), (1, -1, -1)),
        ((0, 0, 1, 0), (0, 0, 0, 1), (a, b, c)),
        ((1, 0, 0, b), (0, 1, 1, 0), (0, 1, 0)),
        ((1, 0, -c, 0), (0, 1, 0, 1), (0, 0, 1)),
    ]


def three(nodes):
    _, inverse = eliminate([[1, y, z] for y, z in nodes])
    return [((1, 0, z, -y), (0, 1, y, z), w)
            for (y, z), w in zip(nodes, zip(*inverse))]


def check_wedges(terms, a, b, c, full=False, is_special=True):
    T = target(a, b, c)
    norm_sq, ht = 0, 0
    for k, i, j in product(range(3), range(4), range(4)):
        B = sum(w[k]*x[i]*x[j] for x, y, w in terms)
        M = sum(w[k]*(x[i]*y[j]-y[i]*x[j]) for x, y, w in terms)
        C = -sum(w[k]*y[i]*y[j] for x, y, w in terms)
        assert M == T[k][i][j] and B.denominator == C.denominator == 1
        ht = max(ht, abs(B), abs(C))
        norm_sq += C*C
        if full:
            for Q in [2, 2**7, 2**20]:
                QA = sum(w[k]*(Q*x[i]-y[i])*(Q*x[j]+y[j])
                         for x, y, w in terms)
                assert QA.denominator == 1 and QA == Q**2*B+Q*M+C
    if is_special:
        assert b == c == -1
        assert ht <= a
        assert norm_sq == (a*a+7 if len(terms) == 4 else a*a+2*a+5)
        assert norm_sq <= 2*a*a+10


def check_koszul(a, b, c):
    X, Y, Z = target(a, b, c)
    O = [[0]*4 for _ in range(4)]
    neg = lambda M: [[-x for x in row] for row in M]
    blocks = ((O, Z, neg(Y)), (neg(Z), O, X), (Y, neg(X), O))
    K = [r+s+t for row in blocks for r, s, t in zip(*row)]
    det, _ = eliminate(K)
    assert det == 16*(a*b*c)**2
    order = [0, 1, 2, 3, 8, 9, 10, 11, 4, 5, 6, 7]
    H = [[K[i][j] for j in order] for i in order]
    _, inv = eliminate([row[:8] for row in H[:8]])
    diag = [F(-2, b), -2*c, F(-2*a*c, b), -2*a]
    for i, j in product(range(8, 12), repeat=2):
        z = H[i][j]-sum(H[i][k]*inv[k][l]*H[l][j]
                        for k in range(8) for l in range(8) if H[i][k]*H[l][j])
        assert z == diag[i-8]*(i == j)
    if b == c == -1:
        _, inv = eliminate([row[:10] for row in H[:10]])
        assert all((2*v).denominator == 1 for row in inv for v in row)


def check_quartics():
    # Count uncollected terms for a fixed entry of M_x adj(M_w) M_y
    # minus M_y adj(M_w) M_x. Commuting w variables share a monomial.
    count = Counter()
    for swap, i, j, cof, x, y, s, t in product(
            range(2), range(3), range(3), range(2), *[range(3)]*4):
        count[x, y, min(s, t), max(s, t)] += 1
    assert len(count) == 54 and max(count.values()) == 72
    assert sum(1 for _ in combinations(range(12), 4)) == 495


def check_polarization():
    # The identity is bilinear, so it suffices to check all 36 basis pairs.
    pairs = list(combinations(range(4), 2))

    def sharp(m):
        a, b, c, d, e, f = m
        return [-f, e, -d, -c, b, -a]

    def matrix(m):
        return [[sum(t*wedge(i, j, k, l) for t, (k, l) in zip(m, pairs))
                 for j in range(4)] for i in range(4)]

    def pf(m):
        a, b, c, d, e, f = m
        return a*f-b*e+c*d

    basis = [tuple(int(i == j) for j in range(6)) for i in range(6)]
    for u, v in product(basis, repeat=2):
        M, N, U, V = map(matrix, (u, v, sharp(u), sharp(v)))
        beta = pf([x+y for x, y in zip(u, v)]) - pf(u) - pf(v)
        for i, j in product(range(4), repeat=2):
            left = sum(M[i][k]*V[k][j]+N[i][k]*U[k][j] for k in range(4))
            assert left == beta*(i == j)


def main():
    check_polarization()
    check_quartics()
    splits = 0
    triples = 0
    for d in range(1, 257):
        check_wedges(four(d, -1, -1), d, -1, -1, True)
        check_koszul(d, -1, -1)
        found = False
        for s in range(1, isqrt(d)+1):
            t = isqrt(d-s*s)
            if s*s+t*t != d:
                continue
            nodes = [(s, t), (-s, t), (s, -t) if t else (0, s)]
            check_wedges(three(nodes), d, -1, -1, True)
            found = True
            triples += 1
        splits += int(found)
    for a, b, c in product([-3, -2, -1, 1, 2, 3], repeat=3):
        check_wedges(four(a, b, c), a, b, c, is_special=False)
        check_koszul(a, b, c)
    for d in [1, 2, 3]:
        N2 = 2*d*d+10
        assert 72*(d+isqrt(N2)+1)**4 < 2**20
    assert all((y*y+z*z) % 3 for y, z in product(range(3), repeat=2) if y or z)
    print("PASS: 256 four-term constructions, %d split parameters, %d node triples."
          % (splits, triples))
    print("PASS: all 48 entries and exact error norms, q = 1, 7, 20.")
    print("PASS: Koszul, Schur and inverse checks for d = 1..256.")
    print("PASS: 36 basis pairs, 216 signed triples, quartic counts, thresholds and mod 3.")
    print("The universal lower bounds require the proof in the paper.")


if __name__ == "__main__":
    main()
