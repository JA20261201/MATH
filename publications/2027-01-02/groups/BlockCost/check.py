#!/usr/bin/env python3
"""Finite checks of restriction defects and full-block cost (Python >= 3.8).

Run python3 check.py (success: 0), or python3 check.py --negative-control
(deliberate failure: 1). No dependencies. These checks do not prove the
general theorems. All dimensions are over the prime field F_p.

Matrices and bases are tuples of sparse columns {row: coefficient}.
The direct route solves for all cocycles in the total periodic complex.
The second route eliminates witnesses in a single linear relation.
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


def direct(p, N, X, T, Y, last, truncate=False, degrees=None):
    n = len(N)
    # Representatives of (ker X / im N)^Q: Xu=0, Tu in im N.
    target = first(p, ker(p, tuple({**x, **shift(t, n)}
                                   for x, t in zip(X, T)) +
                          tuple(shift(v, n) for v in N)), n)
    defects = []
    for m in (range(1, 2*last+2, 2) if degrees is None else degrees):
        d = differential(p, N, X, T, Y, m, truncate)
        prev = differential(p, N, X, T, Y, m-1)
        check(not any(mul(p, d, prev)), 'total differential does not square to zero')
        image = first(p, ker(p, d), n)
        check(subset(p, N, image) and subset(p, image, target),
              'wrong restriction image containment')
        # Both spaces contain im N, so quotient dimensions cancel.
        defects.append(len(target)-len(image))
    return defects


def relation(p, N, X, T, Y, even=False):
    n = len(N)
    U = basis(p, Y)
    V = mul(p, U, ker(p, mul(p, N, U)))
    W = basis(p, mul(p, Y, ker(p, N)))
    # Solve Tu - Nv = 0, Xu in V. Unknowns: u,v,coefficients in V.
    A = tuple({**t, **shift(x, n)} for t, x in zip(T, X))
    A += tuple({k: p-a for k, a in col.items()} for col in N)
    A += tuple(shift(v, n) for v in V)
    R = basis(p, ({**apply(p, X, block(z, 0, n)),
                   **shift(apply(p, Y, block(z, n, 2*n)), n)}
                  for z in ker(p, A)))
    left = tuple(block(v, 0, n) for v in R)
    right = tuple(block(v, n, 2*n) for v in R)
    B = basis(p, mul(p, right, ker(p, left)))
    check(subset(p, right, V) and subset(p, W, B), 'relation containment')
    D, stage = [], ()
    if even:
        # F_0 = V intersect N(ker T), with X=N when r=2.
        H = basis(p, mul(p, N, ker(p, T)))
        stage = basis(p, mul(p, V, first(p, ker(p, V+H), len(V))))
    for _ in range(len(V)+1):
        base = W + stage
        D.append(len(basis(p, B+base))-len(basis(p, base)))
        nxt = basis(p, mul(p, left, first(p, ker(p, right+stage), len(R))))
        check(subset(p, stage, nxt), 'nonascending preimage filtration')
        if len(nxt) == len(stage):
            return D, len(U)
        stage = nxt
    raise ValueError('filtration failed to stabilize')


def klein(p, N, T, last, all_degrees=False):
    # Work directly with the one-step pairs (Nv,Tv), not (Xu,Yv).
    # For subspaces A,B, intersection dimension is rank A + rank B - rank(A+B).
    W = basis(p, mul(p, T, ker(p, N)))

    def intersection_dim(A):
        return len(W) + len(basis(p, A)) - len(basis(p, W+A))

    initial = intersection_dim(N)
    stage, D = (), []
    for j in range(1, 2*last+2):
        stage = basis(p, mul(p, N, first(p, ker(p, T+stage), len(N))))
        # Retain only the preimage in im T.
        stage = basis(p, mul(p, stage, first(p, ker(p, stage+T), len(stage))))
        if all_degrees or j % 2:
            D.append(initial-intersection_dim(stage))
    return D


def check_jordan(p, T, lengths):
    # Rank of T^j determines its nilpotent Jordan type.
    for j in range(max(lengths, default=0)+1):
        check(len(basis(p, power(p, T, j))) == sum(max(0, m-j) for m in lengths),
              'wrong construction Jordan type')


def price(r, s, D):
    L = sum(i*(D[i-1]-D[i]) for i in range(1, len(D)))
    return (2 if r == s == 2 else 1)*D[-1] + (2 if s == 2 else 1)*L


def extend(D, last):
    return D + [D[-1]]*(last+1-len(D))


def verify(p, r, s, N, T, expected=None, pad=0, truncate=False):
    X, Y = power(p, N, r-1), power(p, T, s-1)
    check(not any(mul(p, N, X)) and not any(mul(p, T, Y))
          and mul(p, N, T) == mul(p, T, N), 'invalid module')
    D, f = relation(p, N, X, T, Y)
    check(all(a >= b for a, b in zip(D, D[1:])) and D[-1] >= 0, 'bad profile')
    check(f >= price(r, s, D), 'cost violation')
    last = max(3, len(D)+1, len(expected or ())+1)
    want = extend(D, last)
    got = direct(p, N, X, T, Y, last, truncate)
    check(got == want, 'tensor vs relation: {} != {} at p={}, r={}, s={}, n={}'
          .format(got, want, p, r, s, len(N)))
    if r == s == 2:
        check(got == klein(p, N, T, last), 'Klein one-step profile disagreement')
    if expected is not None:
        check(want == extend(expected, last), 'construction profile disagreement')
        check(f == price(r, s, expected)+pad, 'construction cost disagreement')
    return last+1


def construction(r, s, persistent, deaths, padding):
    N, T = [], []

    def node():
        N.append({})
        T.append({})
        return len(N)-1

    def chain(A, length):
        start = end = node()
        for _ in range(length-1):
            nxt = node()
            A[end] = {nxt: 1}
            end = nxt
        return start, end

    for _ in range(padding):
        chain(T, s)
    for ell in [0]*persistent + list(deaths):
        if r == s == 2:
            u = node()
            for j in range(2*ell if ell else 2):
                w = node()
                T[u] = {w: 1}
                if ell or j == 0:
                    u = node()
                    N[u] = {w: 1}
        elif ell == 0:
            v, y = chain(T, s)
            N[v] = {y: 1}
        else:
            u = node()
            for _ in range(ell):
                v, y = chain(T, s)
                w = node()
                N[v], T[u] = {w: 1}, {w: 1}
                u, end = chain(N, r-1)
                N[end] = {y: 1}
    return tuple(N), tuple(T)


def construction_full(r, s, persistent, deaths, padding):
    check(r == 2 and all(d >= 2 for d in deaths), 'invalid full-profile input')
    if s == 2:
        N, T = [], []
        for d in [0]*persistent + list(deaths):
            off = len(N)
            if d == 0:
                n,t = construction(r,s,1,[],0)
                N.extend(shift(x,off) for x in n)
                T.extend(shift(x,off) for x in t)
            else:
                # u_0,...,u_d followed by w_1,...,w_d.
                for j in range(d+1):
                    N.append({off+d+j:1} if j else {})
                    T.append({off+d+j+1:1} if j<d else {})
                N.extend({} for _ in range(d))
                T.extend({} for _ in range(d))
        padN,padT = construction(r,s,0,[],padding)
        off = len(N)
        N.extend(shift(x,off) for x in padN)
        T.extend(shift(x,off) for x in padT)
        return tuple(N),tuple(T)

    N,T = map(list,construction(r,s,persistent,[],padding))
    for d in deaths:
        n,t = map(list,construction(r,s,0,[d//2],0))
        if d % 2:
            # In construction(), the last node is the head u_l of the
            # N-string of length two. Attach an extra N- and T-arrow.
            u = len(n)-1
            w = len(n)
            t[u] = {w:1}
            n.extend([{}, {w:1}])
            t.extend([{}, {}])
        off=len(N)
        N.extend(shift(x,off) for x in n)
        T.extend(shift(x,off) for x in t)
    return tuple(N),tuple(T)


def verify_full(p,s,N,T,expected=None,pad=0):
    Y=power(p,T,s-1)
    check(not any(power(p,N,2)) and not any(mul(p,T,Y)) and
          mul(p,N,T)==mul(p,T,N), 'invalid full-profile module')
    odd,f=relation(p,N,N,T,Y)
    even,g=relation(p,N,N,T,Y,even=True)
    check(f==g,'inconsistent full-block rank')
    last=max(3,len(odd)+1,len(even)+1,len(expected or ()))
    D=[x for pair in zip(extend(odd,last),extend(even,last)) for x in pair]
    want=direct(p,N,N,T,Y,last,degrees=range(1,len(D)+1))
    check(D==want,'full-profile tensor vs relation {} != {}'.format(D,want))
    if s==2:
        check(klein(p,N,T,last+1,all_degrees=True)[:len(D)]==D,
              'full-profile Klein mismatch')
    check(all(a>=b for a,b in zip(D,D[1:])),'full-profile nonmonotonicity')
    cost=(2 if s==2 else 1)*D[-1]+sum(
        (m if s==2 else m//2)*(D[m-2]-D[m-1]) for m in range(2,len(D)+1))
    check(f>=cost,'full-profile cost violation')
    if expected is not None:
        check(D==extend(expected,len(D)-1),'full-profile construction mismatch {} != {}'.format(D,expected))
        check(f==cost+pad,'full-profile construction cost mismatch')
    return len(D)


def exhaustive(p, n, r, s):
    # No simultaneous triangularization assumption or orbit reduction.
    nil = []
    for entries in itertools.product(range(p), repeat=n*n):
        A = tuple({i: a for i, a in enumerate(entries[j:j+n]) if a}
                  for j in range(0, n*n, n))
        if not any(power(p, A, n)):
            nil.append(A)
    left = [A for A in nil if not any(power(p, A, r))]
    right = [A for A in nil if not any(power(p, A, s))]
    for N, T in itertools.product(left, right):
        if mul(p, N, T) == mul(p, T, N):
            yield N, T


def samples(p, r, s, seed):
    # Filtered T-strings. N maps each to a combination of later strings,
    # extended T-linearly from its generator. Add one regular module.
    rng = random.Random(seed)
    for k in range(25):
        lengths = [s] * r if not k else [rng.randint(1, s) for _ in range(r)]
        starts = [sum(lengths[:i]) for i in range(r)]
        n = sum(lengths)
        N, T = [{} for _ in range(n)], [{} for _ in range(n)]
        for i, (a, m) in enumerate(zip(starts, lengths)):
            for t in range(m-1):
                T[a+t] = {a+t+1: 1}
            for j in range(i+1, r):
                b, h = starts[j], lengths[j]
                for d in range(max(h-m, 0), h):
                    c = rng.randrange(p) if k else int(j == i+1 and d == 0)
                    if c:
                        for t in range(h-d):
                            N[a+t][b+d+t] = c
        yield tuple(N), tuple(T)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true',
                        help='omit the final tensor equation; must fail')
    if parser.parse_args().negative_control:
        verify(3, 3, 3, *construction(3, 3, 1, [], 0), truncate=True)
        print('ERROR: missing tail equation went undetected', file=sys.stderr)
        return 2
    count = cases = mixed = 0
    for p, n, r, s in [(2, 3, 2, 2), (2, 3, 4, 2), (2, 3, 2, 4),
                       (2, 3, 4, 4), (3, 2, 3, 3), (5, 2, 5, 5)]:
        pairs = list(exhaustive(p, n, r, s))
        for N, T in pairs:
            count += verify(p, r, s, N, T)
        cases += len(pairs)
        print('exhaustive p={} n={} r={} s={}: {} pairs'.format(p, n, r, s, len(pairs)))
    orders = [(2, 2, 2), (2, 4, 2), (2, 8, 2), (2, 2, 4), (2, 4, 4),
              (3, 3, 3), (3, 3, 9), (3, 9, 3), (5, 5, 5)]
    examples = [(1, [], 0), (0, [1], 0), (0, [2], 0), (0, [4], 0),
                (2, [1, 2, 2, 3], 1), (0, [], 2)]
    for p, r, s in orders:
        for N, T in samples(p, r, s, 328000+r*100+s):
            count += verify(p, r, s, N, T)
            mixed += int(any(mul(p, N, T)))
            cases += 1
        for a, deaths, pad in examples:
            expected = [a+sum(ell > t for ell in deaths)
                        for t in range(max(deaths, default=0)+1)]
            N, T = construction(r, s, a, deaths, pad)
            L = sum(deaths)
            if r == s == 2:
                lengths = [2]*(2*(L+a)+pad) + [1]*len(deaths)
            else:
                lengths = [s]*(a+L+pad) + [2]*L + [1]*((r-2)*L+len(deaths))
            check_jordan(p, T, lengths)
            count += verify(p, r, s, N, T, expected, pad)
            cases += 1
    full_cases=full_count=0
    for p,s in [(2,2),(2,4),(2,8)]:
        for N,T in samples(p,2,s,328002+s):
            full_count+=verify_full(p,s,N,T)
            full_cases+=1
        for a,deaths,pad in [(1,[],0),(0,[2],0),(0,[3],0),(0,[4],0),
                             (0,[5],0),(2,[2,3,4,5,8,9],2),(0,[],2)]:
            D=[a+sum(d>m for d in deaths) for m in range(1,max(deaths,default=1)+1)]
            N,T=construction_full(2,s,a,deaths,pad)
            lengths = ([2]*(2*a+sum(deaths)+pad)+[1]*len(deaths) if s==2 else
                       [s]*(a+sum(d//2 for d in deaths)+pad)
                       +[2]*sum((d+1)//2 for d in deaths)+[1]*len(deaths))
            check_jordan(p,T,lengths)
            full_count+=verify_full(p,s,N,T,D,pad)
            full_cases+=1
    for s in (2,4):
        for N,T in exhaustive(2,3,2,s):
            full_count+=verify_full(2,s,N,T)
            full_cases+=1
    print('FULL PROFILE: {} modules; {} degree comparisons'.format(full_cases,full_count))
    check(mixed >= len(orders), 'mixed-product tests missing')
    print('filtered samples with NT nonzero: {}; constructions: {}'
          .format(mixed, len(orders)*len(examples)))
    print('PASS: {} modules; {} odd-degree comparisons'.format(cases, count))
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
