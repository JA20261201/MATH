#!/usr/bin/env python3
"""Finite restriction/cup checks over prime fields (Python 3.8+, stdlib).

Run python3 check.py; --negative-control should fail with status 1.
All spaces are tuples of sparse columns. The total-complex computation
uses only the two module matrices, not the grid markers. Infinity in
predictions is tested only through the displayed finite horizon.
"""
import argparse
import random
import sys
from math import inf


def check(condition, message):
    if not condition:
        raise ValueError(message)


def add(p, v, a, w):
    """In-place v += a*w."""
    for i, b in w.items():
        c = (v.get(i, 0) + a*b) % p
        if c:
            v[i] = c
        else:
            v.pop(i, None)


def apply(p, A, v):
    out = {}
    for i, a in v.items():
        add(p, out, a, A[i])
    return out


def mul(p, A, B):
    return tuple(apply(p, A, v) for v in B)


def power(p, A, k):
    B = tuple({i: 1} for i in range(len(A)))
    for _ in range(k):
        B = mul(p, A, B)
    return B


def eliminate(p, A, solve=False):
    pivots, null = {}, []
    for j, col in enumerate(A):
        v, w = col.copy(), {j: 1} if solve else {}
        while v:
            i = min(v)
            if i not in pivots:
                a = pow(v[i], -1, p)
                pivots[i] = ({k: b*a % p for k, b in v.items()},
                             {k: b*a % p for k, b in w.items()})
                break
            a = -v[i]
            x, y = pivots[i]
            add(p, v, a, x)
            add(p, w, a, y)
        else:
            if solve:
                null.append(w)
    return tuple(x for x, _ in pivots.values()), tuple(null)


def basis(p, A):
    return eliminate(p, A)[0]


def ker(p, A):
    return eliminate(p, A, True)[1]


def block(v, start, end):
    return {k-start: a for k, a in v.items() if start <= k < end}


def shift(v, n):
    return {i+n: a for i, a in v.items()}


def first(p, A, n):
    return basis(p, (block(v, 0, n) for v in A))


def subset(p, A, B):
    return len(basis(p, A+B)) == len(basis(p, B))


def differential(p, N, X, T, Y, degree):
    # Column block j is in bidegree (degree-j,j). The vertical
    # differential carries the Koszul sign of the horizontal degree.
    n = len(N)
    cols = []
    for j in range(degree+1):
        i = degree-j
        H, K = (X if i % 2 else N), (Y if j % 2 else T)
        for h, k in zip(H, K):
            v = shift(h, n*j)
            add(p, v, (-1)**i, shift(k, n*(j+1)))
            cols.append(v)
    return tuple(cols)


def unit(i):
    return {i: 1}


def target(p, A, B, T):
    # Representatives of the T-fixed part of ker(A)/im(B).
    n = len(A)
    cols = tuple({**a, **shift(t, n)} for a, t in zip(A, T))
    cols += tuple(shift(b, n) for b in B)
    return first(p, ker(p, cols), n)


class Module:
    """Nilpotent arrows; unlisted images are zero."""
    def __init__(self):
        self.N, self.T = [], []

    def node(self):
        self.N.append({})
        self.T.append({})
        return len(self.N)-1

    def string(self, A, length):
        nodes = [self.node() for _ in range(length)]
        for i, j in zip(nodes, nodes[1:]):
            A[i] = unit(j)
        return nodes

    def matrices(self):
        return tuple(self.N), tuple(self.T)


def grid(r, s, ell, h):
    # b: E(h) -> O(ell) with shift one; ell=0 for isolated E(h).
    M = Module()
    count = h+1 if h != inf else (ell if 0 < ell < inf else 1)
    u = M.node()
    for j in range(1, count+1):
        D = {(a, b): M.node() for a in range(r) for b in range(s)
             if not (a == r-1 and b) and not (j > ell and a and b == s-1)}
        for (a, b), v in D.items():
            if (a+1, b) in D:
                M.N[v] = unit(D[a+1, b])
            if (a, b+1) in D:
                M.T[v] = unit(D[a, b+1])
        M.T[u] = unit(D[r-1, 0])
        if j < count or h != inf:
            u = M.node()
            M.N[u] = unit(D[0, s-1])
        elif 0 < ell < inf:
            tail = M.string(M.N, r-1)
            M.N[tail[-1]] = unit(D[r-2, s-1])
    return M.matrices()


def cosyzygy(p, r, s, N, T):
    # Embed M into free copies indexed by coordinate functionals on
    # the socle, via the top-coefficient pairing of k[n,t]/(n^r,t^s).
    n = len(N)
    soc = basis(p, ker(p, tuple({**a, **shift(b, n)} for a, b in zip(N, T))))
    offsets = {min(v): j*r*s for j, v in enumerate(soc)}
    free = Module()
    emb = tuple({} for _ in range(n))
    for _ in soc:
        D = [[free.node() for _ in range(s)] for _ in range(r)]
        for i in range(r):
            for j in range(s):
                if i:
                    free.N[D[i-1][j]] = unit(D[i][j])
                if j:
                    free.T[D[i][j-1]] = unit(D[i][j])
    for i in range(r):
        B = power(p, N, i)
        for j in range(s):
            for col, v in zip(emb, B):
                for k, a in v.items():
                    if k in offsets:
                        col[offsets[k]+(r-1-i)*s+s-1-j] = a
            B = mul(p, T, B)
    piv = {min(v): v for v in basis(p, emb)}
    check(len(piv) == n, 'free embedding not injective')
    rest = [i for i in range(len(free.N)) if i not in piv]
    labels = {k: j for j, k in enumerate(rest)}

    def project(v):
        w = v.copy()
        for k in sorted(piv):
            if k in w:
                add(p, w, -w[k], piv[k])
        return {labels[i]: a for i, a in w.items()}

    out = []
    for A, B in zip((N, T), free.matrices()):
        check(mul(p, B, emb) == mul(p, emb, A), 'embedding not equivariant')
        out.append(tuple(project(B[i]) for i in rest))
    return tuple(out)


def binary(s, length):
    # r=2: length is the number of nonzero positive degrees.
    M = Module()
    if s > 2 and length == inf:
        v = M.string(M.T, s)
        M.N[v[0]] = unit(v[-1])
        return M.matrices()
    u = M.node()
    if s == 2:
        for _ in range(1 if length == inf else length+1):
            w = M.node()
            M.T[u] = unit(w)
            u = M.node()
            M.N[u] = unit(w)
        if length == inf:
            M.T[u] = unit(M.node())
    else:
        for _ in range((length+1)//2):
            v = M.string(M.T, s)
            M.T[u] = M.N[v[0]] = unit(M.node())
            u = M.node()
            M.N[u] = unit(v[-1])
        if length % 2 == 0:
            v, w = M.node(), M.node()
            M.T[u] = M.N[v] = unit(w)
    return M.matrices()


def direct_sum(p, parts, rng):
    # Simultaneous conjugation by elementary transvections mixes summands.
    N, T = [], []
    for A, B in parts:
        d = len(N)
        N.extend(shift(v, d) for v in A)
        T.extend(shift(v, d) for v in B)
    for _ in range(len(N)//3):
        i, j = rng.sample(range(len(N)), 2)
        a = rng.randrange(1, p)
        for A in (N, T):
            for v in A:
                if j in v:
                    add(p, v, a*v[j], unit(i))
            add(p, A[j], -a, A[i])
    return tuple(N), tuple(T)


def rank_mod(p, A, B):
    return len(basis(p, A+B))-len(B)  # B is already independent


def test(p, r, s, N, T, blocks, rounds, negative=False):
    X, Y, L, I = power(p, N, r-1), power(p, T, s-1), power(p, N, r-2), power(p, N, 0)
    check(mul(p, N, T) == mul(p, T, N), 'NT != TN')
    check(not any(mul(p, N, X)+mul(p, T, Y)), 'orders violated')
    fixed = [target(p, N, X, T), target(p, X, N, T)]
    prev = differential(p, N, X, T, Y, 0)
    lifts, cups = {}, {}
    stop = 2*rounds
    for m in range(1, stop+1):
        D = differential(p, N, X, T, Y, m)
        check(not any(mul(p, D, prev)), 'total differential square')
        prev = D
        lifts[m] = first(p, ker(p, D), len(N))
        A, F = lifts[m], fixed[m % 2]
        check(subset(p, N if m % 2 else X, A) and subset(p, A, F),
              'restriction containment')
        want = sum(m <= length for length in blocks) if r == 2 else sum(
            (m-1)//2 < (ell if m % 2 else h) for _, ell, h in blocks)
        check(len(F)-len(A) == want, 'defect dimension at degree %d' % m)
        cups[m] = L if m % 2 else I
    if negative:
        cups[2] = tuple({} for _ in N)  # intentionally erase b_0
    for m in range(1, stop):
        A, F, c = lifts[m], fixed[m % 2], cups[m]
        check(subset(p, mul(p, c, F), fixed[1-m % 2]) and
              subset(p, mul(p, c, A), lifts[m+1]), 'alpha not well-defined')
        got = rank_mod(p, mul(p, c, F), lifts[m+1])
        want = sum(m < length for length in blocks) if r == 2 else sum(
            (kind == 'a' and m//2 < h) if m % 2 else
            (kind == 'b' and m//2 < ell) for kind, ell, h in blocks)
        check(got == want, 'degree %d alpha rank %d, expected %d' % (m, got, want))
        if m+2 <= stop:
            check(subset(p, A, lifts[m+2]), 'u not well-defined')
            check(rank_mod(p, F, lifts[m+2]) == len(F)-len(lifts[m+2]), 'u not onto')
            square = mul(p, cups[m+1], mul(p, c, F))
            if r == 2:
                check(square == F, 'alpha squared != u')
            else:
                check(subset(p, square, lifts[m+2]), 'alpha squared nonzero')
        if m+3 <= stop:
            check(mul(p, c, F) == mul(p, cups[m+2], F), 'u alpha != alpha u')
    if r == 2:
        return 0
    # ker(a_0) lifted to fixed odd representatives, then reduced modulo
    # the degree-three liftable subspace to obtain u ker(a_0).
    F = fixed[1]
    K = first(p, ker(p, mul(p, cups[1], F)+lifts[2]), len(F))
    check(subset(p, mul(p, cups[2], fixed[0]), mul(p, F, K)+lifts[3]),
          'im b_0 not in u ker a_0')
    # Reconstruct the two intersection tables R,S from projected ranks.
    # The finite cutoffs are just a test window. The appended infinity
    # denotes the entire space, not an extrapolation of a stable kernel.
    indices = list(range(rounds))+[inf]
    tables, left = {}, {}
    for m in (1, 2):
        F = fixed[m % 2]
        R = {}
        for i in indices:
            source = F if i == inf else lifts[m+2*i]
            left[m, i] = len(source)-len(lifts[m])
            image = mul(p, cups[m], source)
            raw = rank_mod(p, image, lifts[m+1])
            for j in indices:
                if j == inf:
                    projected = 0
                else:
                    # In O_1 the image of F_j is represented modulo
                    # lifts[3] by lifts[1+2*j] for j>=1, zero for j=0.
                    d = 2+2*j if m == 1 else max(3, 1+2*j)
                    projected = rank_mod(p, image, lifts[d])
                R[i, j] = raw-projected
                want = sum((kind == 'a' and ell <= i and h <= j) if m == 1 else
                           (kind == 'b' and h <= i and ell <= j)
                           for kind, ell, h in blocks)
                check(R[i, j] == want, 'flag rank table at (%s,%s,%s)' % (m, i, j))
        tables[m] = R
    recovered = []
    for m, R in tables.items():
        for a, i in zip(indices, indices[1:]):
            for b, j in zip(indices, indices[1:]):
                count = R[i, j]-R[a, j]-R[i, b]+R[a, b]
                check(count >= 0, 'negative pair multiplicity')
                pair = ('a', i, j) if m == 1 else ('b', j, i)
                recovered.extend([pair]*count)
    pairs = recovered.copy()
    for m in (1, 2):
        for a, i in zip(indices, indices[1:]):
            count = left[m, i]-left[m, a]-sum(pair[m] == i for pair in pairs)
            check(count >= 0, 'negative isolated multiplicity')
            recovered.extend([('O', i, 0) if m == 1 else ('E', 0, i)]*count)
    check(sorted(recovered) == sorted(blocks), 'multiplicity reconstruction')
    return sum(map(len, tables.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    rng = random.Random(330)
    rounds = 5
    examples = sums = entries = 0
    for p, r, s in [(2, 4, 2), (3, 3, 3), (2, 4, 4), (5, 5, 5), (2, 2, 2), (2, 2, 4)]:
        if r == 2:
            blocks = [1, 2, 3, 4, 5, inf]
            parts = [binary(s, length) for length in blocks]
        else:
            blocks = [('b', 2, 1), ('b', 2, 3), ('b', 4, 3), ('b', 3, inf),
                      ('b', inf, inf), ('E', 0, 1), ('E', 0, 3), ('E', 0, inf),
                      ('a', 1, 1), ('a', 3, 1), ('a', 3, 3), ('a', inf, 2),
                      ('a', inf, inf), ('O', 1, 0), ('O', 3, 0), ('O', inf, 0)]
            parts = []
            for kind, ell, h in blocks:
                if kind in ('b', 'E'):
                    parts.append(grid(r, s, ell, h))
                else:
                    base = grid(r, s, h+1 if h else 0, ell)
                    parts.append(cosyzygy(p, r, s, *base))
        for block, part in zip(blocks, parts):
            entries += test(p, r, s, *part, [block], rounds, args.negative_control)
            examples += 1
        if r == 2:
            groups = [list(range(len(parts)))]
        elif r <= 4:
            groups = [[0, 1, 3, 7, 8, 8, 11, 15], [2, 4, 6, 9, 12, 14]]
        else:
            groups = [[0, 7, 8, 15]]
        for indices in groups:
            N, T = direct_sum(p, [parts[i] for i in indices], rng)
            entries += test(p, r, s, N, T, [blocks[i] for i in indices], rounds)
            sums += 1
        print('PASS p=%d r=%d s=%d: %d single, %d mixed' %
              (p, r, s, len(parts), len(groups)))
    print('PASS: %d single modules, %d mixed sums; degrees 1..%d; %d flag ranks' %
          (examples, sums, 2*rounds, entries))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
