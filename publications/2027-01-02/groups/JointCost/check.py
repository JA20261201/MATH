#!/usr/bin/env python3
"""Exact, finite joint-relation checks. Python 3.8+, standard library only.

Run python3 check.py, or python3 check.py --negative-control (expected
status 1). These examples are not a proof. Vectors are sparse columns
over F_p. The input relations live in U + U, left coordinate first.
The recovery and tensor routes see matrices, not construction labels.
"""
import argparse
import itertools
import random
import sys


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


def differential(p, N, X, T, Y, degree, truncate=False):
    # Column block j is in bidegree (degree-j,j). The vertical
    # differential carries the Koszul sign of the horizontal degree.
    n = len(N)
    cols = []
    for j in range(degree+1):
        i = degree-j
        H, K = (X if i % 2 else N), (Y if j % 2 else T)
        for h, k in zip(H, K):
            v = shift(h, n*j)
            if not (truncate and j == degree):
                add(p, v, (-1)**i, shift(k, n*(j+1)))
            cols.append(v)
    return tuple(cols)


def unit(i):
    return {i: 1}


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


def realize(p, r, s, f, R, S, W, Wp, C):
    # Use the first f coordinates of M for U, even for noncoordinate flags.
    U = tuple(map(unit, range(f)))
    flags = extend(p, extend(p, W, Wp), U)
    coords = dual(p, flags)
    N, T = [{} for _ in U], [{} for _ in U]

    def nodes(n):
        start = len(N)
        N.extend({} for _ in range(n))
        T.extend({} for _ in range(n))
        return list(range(start, start+n))

    def connect(A, chain):
        for i, j in zip(chain, chain[1:]):
            A[i] = unit(j)

    heads = []
    for i, b in enumerate(flags):
        chain = nodes(s-1)
        connect(T, chain)
        T[chain[-1]] = b
        h = chain[0]
        heads.append(unit(h))
        length = 1 if i < len(W) else 2 if i < len(Wp) else r
        connect(N, [h]+nodes(length-1))
    lift = mul(p, heads, coords)
    for i, edge in enumerate(extend(p, R, S)):
        a, b = block(edge, 0, f), block(edge, f, 2*f)
        v = nodes(r)
        connect(N, v)
        T[v[0]] = apply(p, T, apply(p, lift, b))
        u = nodes(r-1 if i < len(R) else 1)
        connect(N, u)
        N[u[-1]] = a
        for x, y in zip(u, v[-len(u):]):
            T[x] = unit(y)
    for c in C:
        z, = nodes(1)
        N[z] = c
    return tuple(N), tuple(T)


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


def profile(p, f, edges, flag, stage):
    left = tuple(block(v, 0, f) for v in edges)
    right = tuple(block(v, f, 2*f) for v in edges)
    B = basis(p, mul(p, right, ker(p, left)))
    check(subset(p, flag, B), 'flag outside multivalued part')
    check(subset(p, stage, mul(p, left, ker(p, right))), 'invalid seed')
    values = []
    for _ in range(f+1):
        base = flag+stage
        values.append(len(basis(p, B+base))-len(basis(p, base)))
        z = first(p, ker(p, right+stage), len(edges))
        nxt = basis(p, mul(p, left, z))
        check(subset(p, stage, nxt), 'nonascending preimage filtration')
        if len(nxt) == len(stage):
            return values
        stage = nxt
    raise ValueError('filtration did not stabilize')


def target(p, A, B, T):
    # Representatives of the T-fixed part of ker(A)/im(B).
    n = len(A)
    cols = tuple({**a, **shift(t, n)} for a, t in zip(A, T))
    cols += tuple(shift(b, n) for b in B)
    return first(p, ker(p, cols), n)


def compare(p, N, X, T, Y, odd, even, negative):
    n = len(N)
    targets = [target(p, N, X, T), target(p, X, N, T)]
    prev = differential(p, N, X, T, Y, 0)
    rounds = max(3, len(odd)+1, len(even)+1)
    for degree in range(1, 2*rounds+1):
        d = differential(p, N, X, T, Y, degree, negative and degree == 2)
        check(not any(mul(p, d, prev)), 'differential square nonzero')
        image = first(p, ker(p, d), n)
        fixed = targets[degree % 2]
        boundary = N if degree % 2 else X
        check(subset(p, boundary, image) and subset(p, image, fixed),
              'restriction image containment')
        # The same boundary space cancels on both sides.
        got = len(fixed)-len(image)
        seq = odd if degree % 2 else even
        want = seq[min((degree-1)//2, len(seq)-1)]
        check(got == want, 'degree {}: tensor defect {}, relation defect {}'
              .format(degree, got, want))
        prev = d
    return rounds


def verify(p, r, s, data, negative=False):
    f, R, S, W, Wp, C, expected = data
    R, S, W, Wp, C = (basis(p, V) for V in (R, S, W, Wp, C))
    check(subset(p, R, S) and subset(p, W, Wp), 'invalid nesting')
    odd = profile(p, f, R, W, ())
    even = profile(p, f, S, Wp, C)
    if expected is not None:
        for seq, want in zip((odd, even), expected):
            for j in range(max(len(seq), len(want))):
                check(seq[min(j, len(seq)-1)] == want[min(j, len(want)-1)],
                      'unexpected example profile: {} vs {}'.format(seq, want))
    N, T = realize(p, r, s, f, R, S, W, Wp, C)
    dim = s*f+(r-1)*(f-len(Wp))+len(Wp)-len(W)
    dim += (r+1)*len(S)+(r-2)*len(R)+len(C)
    check(len(N) == dim <= (s+5*r-2)*f, 'dimension mismatch')
    X, Y = power(p, N, r-1), power(p, T, s-1)
    check(not any(mul(p, N, X)) and not any(mul(p, T, Y)) and
          mul(p, N, T) == mul(p, T, N) and not any(mul(p, N, power(p, T, 2))),
          'operator identities failed')
    U = tuple(map(unit, range(f)))
    equal(p, Y, U, 'YM')
    check(not any(N[:f]), 'NU nonzero')
    for A, B, edges, flag, name in ((X, N, R, W, 'R'), (N, X, S, Wp, 'S')):
        got, mark = recover(p, f, A, B, T, Y)
        equal(p, got, edges, name)
        equal(p, mark, flag, name+' flag')
    H = mul(p, N, ker(p, T))
    equal(p, first(p, ker(p, U+H), f), C, 'C')
    return compare(p, N, X, T, Y, odd, even, negative)


def named(p):
    # x -> y -> 0, with a common first vector and identical profiles.
    x, y, z = unit(0), unit(1), unit(2)
    path = (unit(2), {0: 1, 3: 1}, y)
    yield 2, path, path, (), (), (), ([1, 1, 0], [1, 1, 0])
    yield 0, (), (), (), (), (), ([0], [0])
    # Shared persistent head.
    yield 1, (y,), (y,), (), (), (), ([1], [1])
    # Finite odd and persistent even need distinct heads; W' hides x.
    short = (z, x)
    yield 2, short, short+(unit(3),), (), (x,), (), ([1, 0], [1])
    # Persistent odd maps to an even finite first vector.
    yield 2, (z,), path, (), (), (), ([1], [1, 1, 0])
    # A longer odd path projects onto a shorter even path.
    long = (unit(3), {0: 1, 4: 1}, {1: 1, 5: 1}, z)
    yield 3, long, long+(unit(5),), (), (), (z,), ([1, 1, 1, 0], [1, 1, 0])
    # Noncoordinate proper flags, overlapping endpoints, nonzero C.
    a, b = {0: 1, 1: p-1}, {1: 1, 2: 1}
    R = (shift(a, 3), {0: 1, 4: 1}, {0: 1, 5: 1}, z)
    yield 3, R, R+(shift(b, 3), a), (a,), (a, b), (a,), None


def lines(p):
    # Exhaust every f=1 admissible pair and flag choice.
    point = (unit(0),)
    spaces = [(), (unit(1),), (unit(0), unit(1))]
    spaces += [({0: 1, 1: i},) for i in range(1, p)]
    spaces.append(point)
    for R, S in itertools.product(spaces, repeat=2):
        if not subset(p, R, S):
            continue
        for W, Wp, C in itertools.product(((), point), repeat=3):
            if (subset(p, W, Wp) and subset(p, C, S)
                    and subset(p, tuple(shift(w, 1) for w in W), R)
                    and subset(p, tuple(shift(w, 1) for w in Wp), S)):
                yield 1, R, S, W, Wp, C, None


def samples(p):
    rng = random.Random(329+p)

    def draw(n, k):
        return tuple({i: a for i in range(n) if (a := rng.randrange(p))}
                     for _ in range(k))
    for f in (2, 3, 4):
        for j in range(5):
            W = draw(f, j % 2)
            Wp = W+draw(f, (j//2) % 2)
            C = draw(f, j % 3)
            R = tuple(shift(w, f) for w in W)+draw(2*f, f)
            S = R+tuple(shift(w, f) for w in Wp)+C+draw(2*f, j % f)
            yield f, R, S, W, Wp, C, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true',
                        help='omit the degree-two terminal equation')
    if parser.parse_args().negative_control:
        verify(3, 3, 3, next(named(3)), True)
        print('ERROR: missing terminal equation went undetected', file=sys.stderr)
        return 2
    total = rounds = 0
    for p, r, s in [(2, 4, 4), (3, 3, 3), (5, 5, 5),
                    (2, 4, 8), (2, 8, 4), (3, 9, 3), (3, 3, 9)]:
        cases = list(named(p))
        if r == s:
            cases += list(lines(p))+list(samples(p))
        count = sum(verify(p, r, s, case) for case in cases)
        print('p={} r={} s={}: {} modules, {} checks per parity'
              .format(p, r, s, len(cases), count))
        total += len(cases)
        rounds += count
    print('PASS: {} modules; {} odd and {} even degree comparisons'
          .format(total, rounds, rounds))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
