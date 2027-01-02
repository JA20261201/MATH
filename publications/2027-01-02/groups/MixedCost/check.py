#!/usr/bin/env python3
"""Prime-field checks of the marked grid theorem and elementary completion.

Python 3.8+, standard library. Adapted from the JointCost and DefectModules
controls. Matrices are tuples of sparse columns. No basis labels outside K
are passed to relation recovery or signed tensor computation. We compare
cup maps by their graphs modulo the predicted denominators, not just ranks.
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


def equal(p, A, B, name):
    check(subset(p, A, B) and subset(p, B, A), name + ' space mismatch')


def extend(p, A, B):
    # Preserve the input columns, not just their span.
    out = ()
    for v in A+B:
        if not subset(p, (v,), out):
            out += (v,)
    return out


def dual(p, B):
    # Coordinates of each standard vector in the square basis B.
    cols = []
    for i in range(len(B)):
        z, = ker(p, B+(unit(i),))
        a = -pow(z[len(B)], -1, p)
        cols.append({j: a*b % p for j, b in z.items() if j < len(B)})
    return tuple(cols)


def recover(p, f, A, B, T, Y):
    # Solve Tu-Bv=0 together with vanishing of Au outside U.
    n = len(A)
    cols = tuple({**t, **shift(block(a, f, n), n)} for t, a in zip(T, A))
    cols += tuple({k: -x % p for k, x in v.items()} for v in B)
    edges = []
    for z in ker(p, cols):
        a = apply(p, A, block(z, 0, n))
        b = apply(p, Y, block(z, n, 2*n))
        check(all(i < f for i in set(a) | set(b)), 'endpoint outside U')
        edges.append({**a, **shift(b, f)})
    return basis(p, edges), basis(p, mul(p, Y, ker(p, B)))


def intersect(p, A, B):
    return basis(p, mul(p, A, first(p, ker(p, A+B), len(A))))


def realize(p, r, s, n, R, S, W, Wp, C):
    # The first f coordinates are the given space K. Adapt to both flags.
    f, V = len(n), ker(p, n)
    flags = extend(p, W, intersect(p, Wp, V))
    flags = extend(p, extend(p, extend(p, flags, Wp), V), power(p, n, 0))
    coords = dual(p, flags)
    N, T = list(n), [{} for _ in n]

    def row(length):
        cells = list(range(len(N), len(N)+length))
        N.extend([unit(i) for i in cells[1:]]+[{}])
        T.extend({} for _ in cells)
        return cells

    heads = []
    for i, b in enumerate(flags):
        width = 1 if not apply(p, n, b) else r-1
        m = 1 if i < len(W) else r-1 if i < len(Wp) else r
        cells = row(m)
        heads.append(unit(cells[0]))
        for _ in range(s-2):
            nxt = row(width)
            for j, k in zip(cells, nxt):
                T[j] = unit(k)
            cells = nxt
        for j in cells:
            T[j] = b
            b = apply(p, n, b)
    lift = mul(p, heads, coords)
    for i, edge in enumerate(extend(p, R, S)):
        a, b = block(edge, 0, f), block(edge, f, 2*f)
        v = row(r)
        d = apply(p, T, apply(p, lift, b))
        for j in v:
            T[j] = d
            d = apply(p, N, d)
        u = row(r-1 if i < len(R) else 1)
        N[u[-1]] = a
        for j, k in zip(u, v[-len(u):]):
            T[j] = unit(k)
    for c in C:
        z, = row(1)
        N[z] = c
    return tuple(N), tuple(T)


def profile(p, f, edges, flag, stage, rounds):
    left = tuple(block(v, 0, f) for v in edges)
    right = tuple(block(v, f, 2*f) for v in edges)
    B = basis(p, mul(p, right, ker(p, left)))
    check(subset(p, flag, B), 'flag outside multivalued part')
    check(subset(p, stage, mul(p, left, ker(p, right))), 'invalid seed')
    denominators = []
    for _ in range(rounds):
        denominators.append(basis(p, flag+intersect(p, B, stage)))
        z = first(p, ker(p, right+stage), len(edges))
        nxt = basis(p, mul(p, left, z))
        check(subset(p, stage, nxt), 'preimage filtration')
        stage = nxt
    return B, denominators


def correspondence(p, A, B, T, Y):
    # Graph x -> Yv modulo Y(ker B), with Ax=0, Tx=Bv.
    d = len(A)
    cols = tuple({**a, **shift(t, d)} for a, t in zip(A, T))
    cols += tuple(shift({k: -a % p for k, a in b.items()}, d) for b in B)
    G = tuple({**block(z, 0, d), **shift(apply(p, Y, block(z, d, 2*d)), d)}
              for z in ker(p, cols))
    return basis(p, G)


def compare(p, r, N, X, T, Y, odd, even, rounds, blocks, negative):
    d, f = len(N), len(basis(p, Y))
    fixed = [target(p, N, X, T), target(p, X, N, T)]
    graphs = [correspondence(p, N, X, T, Y), correspondence(p, X, N, T, Y)]
    L, I = power(p, N, r-2), power(p, N, 0)
    den, image = {}, {}
    stop = 2*rounds
    prev = differential(p, N, X, T, Y, 0)
    for m in range(1, stop+1):
        D = differential(p, N, X, T, Y, m)
        check(not any(mul(p, D, prev)), 'total differential square')
        prev = D
        image[m] = first(p, ker(p, D), d)
        F, G = fixed[m % 2], graphs[m % 2]
        check(subset(p, N if m % 2 else X, image[m]) and subset(p, image[m], F),
              'restriction containment')
        B, filtration = odd if m % 2 else even
        den[m] = filtration[(m-1)//2]
        # Both projections are onto. Modulo the right denominator, the
        # preimage of zero must be *exactly* the restriction image.
        equal(p, first(p, G, d), F, 'left projection')
        right = tuple(block(z, d, d+f) for z in G)
        equal(p, right, B, 'right projection')
        coeff = first(p, ker(p, right+den[m]), len(G))
        equal(p, first(p, mul(p, G, coeff), d), image[m], 'restriction kernel')
        dim = len(F)-len(image[m])
        check(dim == len(B)-len(den[m]), 'defect dimension')
        if blocks is not None:
            want = sum((m-1)//2 < (ell if m % 2 else h) for _, ell, h in blocks)
            check(dim == want, 'string dimensions')

    for m in range(1, stop):
        F, G = fixed[m % 2], graphs[m % 2]
        for step in (1, 2):
            j = m+step
            if j > stop:
                continue
            # alpha is L,1 on representatives but 1,L on relation heads.
            # u is the identity on both sides, followed by projection.
            c = L if step == 1 and m % 2 else I
            a = L if step == 1 and not m % 2 else I
            if negative and m == 2 and step == 1:
                a = tuple({} for _ in N)  # deliberately erase the reverse map
            check(subset(p, mul(p, c, image[m]), image[j]), 'representative map')
            check(subset(p, mul(p, a, den[m]), den[j]), 'head map')
            out = tuple({**apply(p, c, block(z, 0, d)),
                         **shift(apply(p, a, block(z, d, d+f)), d)} for z in G)
            allowed = graphs[j % 2]+tuple(shift(v, d) for v in den[j])
            check(subset(p, out, allowed), 'cup graph at degrees %d -> %d' % (m, j))
            if blocks is not None:
                rank = len(basis(p, mul(p, c, F)+image[j]))-len(image[j])
                if step == 2:
                    want = len(F)-len(image[j])
                else:
                    want = sum((kind == 'a' and m//2 < h) if m % 2 else
                               (kind == 'b' and m//2 < ell) for kind, ell, h in blocks)
                check(rank == want, 'string cup rank')


def verify(p, r, s, data, negative=False):
    n, R, S, W, Wp, C, blocks = data
    f = len(n)
    R, S, W, Wp, C = (basis(p, space) for space in (R, S, W, Wp, C))
    A = power(p, n, r-2)
    check(not any(mul(p, n, A)), 'nilpotence on K')
    check(subset(p, R, S) and subset(p, W, Wp) and subset(p, mul(p, A, Wp), W)
          and subset(p, n, C) and subset(p, n, Wp), 'nesting')
    twice = lambda H: H+tuple(shift(v, f) for v in H)
    check(not any(mul(p, twice(n), R)) and subset(p, mul(p, twice(A), S), R),
          'relation transport')
    rounds = 5
    odd = profile(p, f, R, W, (), rounds)
    even = profile(p, f, S, Wp, C, rounds)
    N, T = realize(p, r, s, n, R, S, W, Wp, C)
    check(len(N) <= (5*r+(s-2)*(r-1))*f, 'size bound')
    X, Y = power(p, N, r-1), power(p, T, s-1)
    check(not any(mul(p, N, X)+mul(p, T, Y)) and mul(p, N, T) == mul(p, T, N),
          'operator identities')
    U = tuple(map(unit, range(f)))
    equal(p, Y, U, 'YM')
    check(N[:f] == n, 'action on YM')
    for A, B, edges, flag, name in ((X, N, R, W, 'R'), (N, X, S, Wp, 'S')):
        got, mark = recover(p, f, A, B, T, Y)
        equal(p, got, edges, name)
        equal(p, mark, flag, name+' flag')
    equal(p, intersect(p, U, mul(p, N, ker(p, T))), C, 'C')
    compare(p, r, N, X, T, Y, odd, even, rounds, blocks, negative)


def elementary(p, r, blocks):
    """Build elementary diagrams directly in completed Jordan coordinates."""
    n, odd, even, ht, dummy = [], [], [], [], []
    cost = reverse = 0

    def chain(length):
        i = len(n)
        n.extend([unit(j) for j in range(i+1, i+length)]+[{}])
        return i, len(n)-1

    def edges(lst, finite):
        if not lst:
            return []
        seq = [None]+lst+([None] if finite else [])
        return list(zip(seq, seq[1:]))

    for kind, ell, h in blocks:
        no = 1 if ell == inf else ell
        ne = 1 if h == inf else max(h, ell if kind == 'b' else 0)
        pi = min(no, ne) if kind == 'a' else 0
        q = min(no, ne) if kind == 'b' else 0
        reverse += 0 if kind != 'b' else 1 if h == inf else ell
        cost += no+ne-pi+(r-3)*q
        o, e = [], []
        for _ in range(pi+q):
            i, j = chain(r-1 if q else 1)
            e.append(i)
            o.append(j)
        while len(o) < no:  # unmatched odd -> dummy even
            i, _ = chain(1)
            dummy.append(unit(i))
            o.append(i)
        while len(e) < ne:  # unmatched even <- dummy odd
            i, _ = chain(1)
            e.append(i)
        if ne > h:
            ht.append(unit(e[-1]))
        odd.extend(edges(o, ell != inf))
        even.extend(edges(e, h != inf))
    f = len(n)
    check(cost == f, 'completion cost')
    n = tuple(n)
    check(len(basis(p, power(p, n, r-2))) == reverse, 'reverse rank')  # partial permutation

    def pairs(seq):
        return tuple({**(unit(a) if a is not None else {}),
                      **(unit(b+f) if b is not None else {})} for a, b in seq)

    Wp = n+tuple(dummy)
    S = pairs(even)+Wp+tuple(shift(x, f) for x in Wp)
    return n, pairs(odd), S, (), Wp, Wp+tuple(ht), blocks


def sharing():
    # p=r=s=3, H=3, ell=2, D=1. Both arrows use some of the
    # same states. Completion costs 8 rather than the elementary 9.
    f = 8
    x1, x2, x3, x4, y1, y2, z1, z2 = map(unit, range(f))
    n = ({}, {}, {}, {}, z1, z2, {}, {})
    y3 = {3: 2}                  # -x4
    v1, v2, v3 = x1, {1: 1, 4: 1}, {2: 1, 5: 1}

    def edges(*states):
        return tuple({**a, **shift(b, f)}
                     for a, b in zip(({},)+states, states+({},)))

    R = edges(z1, z2)+edges(x1, x2, x3, x4)
    # Pull back both coordinates of S along K -> K/nK.
    S = edges(y1, y2, y3)+edges(v1, v2, v3)+n+tuple(shift(v, f) for v in n)
    blocks = [('b', 2, 3), ('a', 4, 3)]
    check(len(elementary(3, 3, blocks)[0]) == 9, 'separate construction cost')
    return n, R, S, (), n, n, blocks


def samples(p, r):
    # Include intermediate Jordan lengths where available. Arbitrary
    # extra generators are closed under the two required transports.
    rng = random.Random(331+p+r)
    for j in range(6):
        n = []
        for length in (r-1, 1, 1 if j < 3 else r-2):
            n.extend([unit(i) for i in range(len(n)+1, len(n)+length)]+[{}])
        n = tuple(n)
        f = len(n)
        L, V = power(p, n, r-2), ker(p, n)

        def draws(space, count):
            return tuple(apply(p, space, {i: rng.randrange(p) for i in range(len(space))})
                         for _ in range(count))

        def right(A):
            return tuple(shift(v, f) for v in A)

        U = tuple(map(unit, range(f)))
        W = draws(V, j % 2)
        Wp = W+n+draws(U, j % 3)
        W += mul(p, L, Wp)
        C = n+draws(U, j // 2)
        R = right(W)+draws(V+right(V), 2)
        S = R+right(Wp)+C+draws(U+right(U), 2)
        R += mul(p, L+right(L), S)
        yield n, R, S, W, Wp, C, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        verify(3, 3, 3, elementary(3, 3, [('b', 2, 1)]), True)
        sys.exit(2)
    total = 0
    for p, r, s in ((3, 3, 3), (2, 4, 4), (5, 5, 5), (2, 4, 8), (3, 3, 9)):
        cases = [[('b', 2, 1)], [('b', 2, 3)], [('b', 3, inf)],
                 [('b', inf, inf), ('a', 2, 1)],
                 [('b', 2, 2), ('a', inf, 2), ('O', 1, 0), ('E', 0, inf)]]
        for blocks in cases:
            verify(p, r, s, elementary(p, r, blocks))
        extra = list(samples(p, r)) if r == s else []
        for data in extra:
            verify(p, r, s, data)
        total += len(cases)+len(extra)
        print('PASS p=%d r=%d s=%d: %d completed, %d sampled' %
              (p, r, s, len(cases), len(extra)))
    verify(3, 3, 3, sharing())
    print('PASS p=r=s=3: shared cost 8 vs elementary cost 9')
    total += 1
    print('PASS %d modules: exact marked relations, signed tensor degrees 1..10, '
          '%d alpha and %d u graphs' % (total, total*9, total*8))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
