#!/usr/bin/env python3
"""Direct characteristic-two checks of the alternating-chain realization.

Standard library only. Matrices are columns of binary integers (bit i = row i).
Build diagrams from string lists, complete them, realize N and T, then recover
the two actual relations and compute restriction using the tensor resolution.
Check the cup action in specified lifted head bases, not only its ranks.
These finite examples check attainment, not the universal minimum.
"""
import argparse
from math import inf
import sys


def need(ok, message):
    if not ok:
        raise ValueError(message)


def apply(M, x):
    y = 0
    while x:
        bit = x & -x
        y ^= M[bit.bit_length()-1]
        x ^= bit
    return y


def mul(A, B):
    return tuple(apply(A, v) for v in B)


def eliminate(cols, labels=None):
    # Keep the given labels under the same column operations.
    # Returned dependencies span the label image of the kernel.
    piv, deps = {}, []
    for i, x in enumerate(cols):
        y = 0 if labels is None else labels[i]
        while x:
            j = x.bit_length()
            if j not in piv:
                piv[j] = (x, y)
                break
            z, w = piv[j]
            x ^= z
            y ^= w
        else:
            if y:
                deps.append(y)
    return tuple(a for a, _ in piv.values()), tuple(deps)


def basis(cols):
    return eliminate(cols)[0]


def null_image(cols, labels):
    return basis(eliminate(cols, labels)[1])


def subset(A, B):
    return len(basis(A+B)) == len(basis(B))


def equal(A, B, name):
    need(subset(A, B) and subset(B, A), name+' mismatch')


def units(d):
    return tuple(1 << i for i in range(d))


def prediction(r, blocks):
    # The manuscript expression; independent of the chain generator.
    num = m = F = d = j = 0
    for kind, ell, h in blocks:
        num += 1 if ell == inf else 2*ell
        num += 2 if h == inf else 2*h+int(h > 0)
        if kind == 'a':
            F += 1
            m += 1 if ell == inf else h+1
            d += ell == h < inf
        if kind == 'b':
            m += 1 if h == inf else ell
            d += ell == h+1 < inf
            j += ell == h == inf
    return num+(r-4)*m+F+d+j


def complete(r, blocks):
    # Node types A=0, B=1. An A-source edge lies in G, a B-source in D.
    types, edges, arrows, heads = [], [[], []], [], []

    def node(t):
        types.append(t)
        return len(types)-1

    def path(t, length, persistent):
        if not length:
            return []
        seq = [node((t+i) % 2) for i in range(length)]
        edges[1-t].append((None, seq[0]))
        for i, j in zip(seq, seq[1:]):
            edges[types[i]].append((i, j))
        if not persistent:
            edges[types[seq[-1]]].append((seq[-1], None))
        return seq

    for kind, ell, h in blocks:
        no = 2 if ell == inf else 2*ell
        ne = 2 if h == inf else 2*h+int(h > 0)
        if kind == 'a' and ell < inf:
            no = max(no, ne)
        if kind == 'b' and h < inf:
            ne = max(ne, no)
        odd, even = path(1, no, ell == inf), path(0, ne, h == inf)
        heads.append((even[0] if even else None, odd[0] if odd else None))
        if kind == 'a':
            arrows.extend(zip(odd, even))
        if kind == 'b':
            arrows.extend(zip(even, odd))
        if kind == 'O' and ell == inf:
            arrows.append((odd[1], odd[0]))

    # Complete unmatched nodes by pi pairs. A new B has both null edges.
    seen = {i for edge in arrows for i in edge}
    need(len(seen) == 2*len(arrows), 'overlapping pairs')
    for i in range(len(types)):
        if i not in seen:
            if types[i]:
                arrows.append((node(0), i))
            else:
                j = node(1)
                arrows.append((i, j))
                edges[0].append((None, j))
                edges[1].append((j, None))

    # pi:A->B gives one shared coordinate; q:B->A gives a long n-string.
    n, lift = [], {None: 0}
    for i, j in arrows:
        need(types[i] != types[j], 'arrow type')
        length = r-1 if types[i] else 1
        lift[i] = 1 << len(n)
        n.extend([1 << (len(n)+k) for k in range(1, length)]+[0])
        lift[j] = 1 << (len(n)-1)
    G, D = ([(lift[i], lift[j]) for i, j in group] for group in edges)
    # Pull back to U: nU is killed on the B side, XU=0 on the A side.
    G.extend((0, v) for v in n if v)
    D.extend((v, 0) for v in n if v)
    return tuple(n), D, G, [(lift[a], lift[b]) for a, b in heads]


def realize(r, n, D, G):
    # The first f coordinates store U. Each new row is an N-string of
    # length k mapping on the next step to a, with T-image of its head b.
    N, T = list(n), [0]*len(n)

    def row(k, a, b):
        for i in range(k):
            N.append(a if i+1 == k else 1 << (len(N)+1))
            T.append(b)
            b = apply(n, b)

    for b in units(len(n)):
        row(r, 0, b)
    for a, b in D:
        row(1, a, b)
    for a, b in G:
        row(r-1, a, b)
    return tuple(N), tuple(T)


def relation(f, H, T):
    # Solve Hv in U; take (Hv,Tv) on that kernel.
    lo = (1 << f)-1
    return null_image(tuple(x >> f for x in H),
                      tuple((x & lo) ^ (y << f) for x, y in zip(H, T)))


def differential(N, X, T, degree):
    # In bidegree (i,j), vertical differential is (-1)^i T = T over F2,
    # since both periodic maps on the second factor equal T.
    d = len(N)
    out = []
    for j in range(degree+1):
        i = degree-j
        H = X if i % 2 else N
        out.extend((x ^ (y << d)) << (d*j) for x, y in zip(H, T))
    return tuple(out)


def fixed(A, B, T):
    # Solve Ax=0, Tx=By, projecting onto x.
    d = len(T)
    cols = tuple(x ^ (y << d) for x, y in zip(A, T))
    return null_image(cols+tuple(b << d for b in B), units(d)+(0,)*d)


def lift_head(A, T, head):
    # Find x with Ax=0 and Tx=head by reducing an augmented column.
    d = len(T)
    cols = tuple(x ^ (y << d) for x, y in zip(A, T))+(head << d,)
    deps = eliminate(cols, units(d+1))[1]
    need(deps and deps[-1] >> d == 1, 'no head lift')
    return deps[-1] ^ (1 << d)


def verify(r, blocks, negative=False):
    n, D, G, heads = complete(r, blocks)
    f = len(n)
    N, T = realize(r, n, D, G)
    d = len(N)
    L = units(d)
    for _ in range(r-2):
        L = mul(N, L)
    X = mul(N, L)
    need(not any(mul(N, X)) and not any(mul(T, T)) and
         mul(N, T) == mul(T, N), 'operator identities')
    equal(basis(T), units(f), 'U')
    need(len(basis(T)) == prediction(r, blocks), 'full-block cost')
    for label, H, pairs in [('D', N, D), ('G', X, G)]:
        want = tuple(a ^ (b << f) for a, b in pairs)
        equal(relation(f, H, T), want, label)

    targets = [fixed(N, X, T), fixed(X, N, T)]
    reps = [[lift_head(A, T, pair[t]) if pair[t] else 0 for pair in heads]
            for t, A in enumerate((N, X))]
    for t in (0, 1):
        need(subset(tuple(reps[t]), targets[t]), 'noninvariant lift')
    images, alive = {}, {}
    prev = differential(N, X, T, 0)
    for m in range(1, STOP+1):
        curr = differential(N, X, T, m)
        need(not any(mul(curr, prev)), 'differential square')
        prev = curr
        # Restriction is the first coordinate of a total cocycle.
        image = null_image(curr, units(d)+(0,)*(m*d))
        images[m] = image
        t = m % 2
        need(subset(N if t else X, image), 'missing boundary')
        alive[m] = {i for i, (_, ell, h) in enumerate(blocks)
                    if (m-1)//2 < (ell if t else h)}
        live = tuple(reps[t][i] for i in sorted(alive[m]))
        dead = tuple(x for i, x in enumerate(reps[t]) if i not in alive[m])
        need(subset(dead, image), 'wrong death')
        equal(image+live, targets[t], 'lifted basis span')
        need(len(image)+len(live) == len(targets[t]), 'basis dependence')

    for m in range(1, STOP):
        for step in (1, 2):
            k = m+step
            if k > STOP:
                continue
            # Actual comparison on P: alpha acts by L,1; u by identity.
            C = L if step == 1 and m % 2 else units(d)
            need(subset(mul(C, images[m]), images[k]), 'cup on relations')
            for i in alive[m]:
                kind = blocks[i][0]
                active = step == 2 or kind == ('a' if m % 2 else 'b')
                if negative and m == 2 and step == 1:
                    active = False  # deliberately erase the backward arrow
                wanted = reps[k % 2][i] if active and i in alive[k] else 0
                got = apply(C, reps[m % 2][i])
                need(subset((got ^ wanted,), images[k]),
                     'cup mismatch at degrees %d -> %d' % (m, k))
    return f, d


STOP = 12


def examples():
    lengths = (1, 2, 3, 4, inf)
    for l in lengths:
        yield [('O', l, 0)]
        yield [('E', 0, l)]
        for h in lengths:
            if h <= l:
                yield [('a', l, h)]
            if 2 <= l <= h+1:
                yield [('b', l, h)]
    yield [('a', 1, 1), ('b', 2, 1)]
    yield [('a', 3, 1), ('b', 2, 4), ('O', inf, 0), ('E', 0, inf)]
    yield [('a', inf, 3), ('b', 4, inf), ('O', 1, 0), ('E', 0, 1)]
    yield [('b', inf, inf), ('a', inf, inf), ('b', 3, 2), ('a', 2, 2)]
    yield [('b', 3, 3), ('b', 3, 3), ('a', 2, 1)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        verify(4, [('b', inf, inf)], True)
        sys.exit(2)
    total = 0
    for r in (4, 8):
        cases = [verify(r, blocks) for blocks in examples()]
        total += len(cases)
        print('PASS r=%d s=2: %d modules, max rank T=%d, max dimension=%d'
              % (r, len(cases), max(f for f, d in cases), max(d for f, d in cases)))
    print('PASS: %d modules, D/G recovery, costs, tensor degrees 1..%d, '
          '%d alpha and %d u maps' % (total, STOP, total*(STOP-1), total*(STOP-2)))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
