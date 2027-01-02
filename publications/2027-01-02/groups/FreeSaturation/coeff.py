#!/usr/bin/env python3
"""Finite prime-field replay for Q-free coefficients and actual syzygies.

Sparse column elimination and tensor differential adapted from BoundedCore.
Coordinate i + f*j means t^j e_i on a free module of rank f over k[t]/t^s.
The obstruction calculation uses one extra t-layer. Separately compute the
restriction image from signed total cocycles. Test the graph of x -> v mod t
where tx = Av, its compatibility with both cups, and connecting isomorphisms.
These are finite controls, not a proof of universal assertions.
"""
import argparse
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


def units(d):
    return tuple(unit(i) for i in range(d))


def expand(D, s, rows=None):
    """Convolution by a polynomial matrix truncated modulo t^s."""
    f = len(D) if rows is None else rows
    return tuple({i+j*f: a for i, a in col.items() if i+j*f < s*f}
                 for j in range(s) for col in D)


def obstruction(p, D, s, r):
    f = len(D)
    lifted = expand(D, s+1)
    result = units(f)
    for _ in range(r):
        result = mul(p, lifted, result)
    check(not any(block(v, 0, f*s) for v in result), 'not divisible by t^s')
    return tuple(block(v, f*s, f*(s+1)) for v in result)


def graph(p, A, B, T, f):
    # Homogeneous equations Bx = 0, Tx - Av = 0. Keep x and v mod t.
    d = len(A)
    cols = tuple({**b, **shift(t, d)} for b, t in zip(B, T))
    cols += tuple({k+d: -a % p for k, a in v.items()} for v in A)
    return basis(p, (block(z, 0, d+f) for z in ker(p, cols)))


def preimage(p, C, U):
    return first(p, ker(p, C+U), len(C))


def induced_rank(p, C, U, W):
    return len(basis(p, mul(p, C, U)+W))-len(basis(p, W))


STOP = 6


def test(p, r, s, D, negative=False):
    f = len(D)
    d = f*s
    T = tuple(unit(i+f) if i+f < d else {} for i in range(d))
    N = expand(D, s)
    X, L, Y = power(p, N, r-1), power(p, N, r-2), power(p, T, s-1)
    check(not any(mul(p, N, X)+mul(p, T, Y)) and mul(p, T, N) == mul(p, N, T),
          'module identities')
    n = expand(D, 1)
    K = obstruction(p, D, s, r)
    check(mul(p, n, K) == mul(p, K, n), 'obstruction commutation')
    # Perturb the lift, including a possible last-to-first entry.
    other = tuple({**v, f*s+f-1-i: 1} for i, v in enumerate(D))
    K2 = obstruction(p, other, s, r)
    delta = tuple(v.copy() for v in K2)
    for v, k in zip(delta, K):
        add(p, v, -1, k)
    num, den, G, F, images, loss = {}, {}, {}, {}, {}, []
    for j, (A, B) in enumerate(((X, N), (N, X))):
        a, b = expand(A[:f], 1), expand(B[:f], 1)
        check(subset(p, mul(p, delta, ker(p, a)), b), 'Tate lift independence')
        den[j] = first(p, ker(p, A), f)
        loss.append(induced_rank(p, K, ker(p, a), b))
        C = tuple({} for _ in K) if negative else K
        cols = tuple({**u, **shift(v, f)} for u, v in zip(a, C))
        num[j] = first(p, ker(p, cols+tuple(shift(v, f) for v in b)), f)
        check(subset(p, b, den[j]) and subset(p, den[j], num[j]), 'nested spaces')
        G[j] = graph(p, A, B, T, f)
        left = tuple(block(v, 0, d) for v in G[j])
        right = tuple(block(v, d, d+f) for v in G[j])
        F[j] = target(p, B, A, T)
        equal(p, left, F[j], 'invariant cycles')
        equal(p, right, num[j], 'obstruction numerator')
        equal(p, mul(p, right, ker(p, left)), den[j], 'kernel reductions')
        images[j] = basis(p, mul(p, left, preimage(p, right, den[j])))
        socle = mul(p, Y, ker(p, mul(p, B, Y)))
        equal(p, images[j], A+socle, 'socle restriction')
        check(len(F[j])-len(images[j]) == len(num[j])-len(den[j]), 'defect size')

    prev = differential(p, N, X, T, Y, 0)
    for m in range(1, STOP+1):
        curr = differential(p, N, X, T, Y, m)
        check(not any(mul(p, curr, prev)), 'signed tensor differential square')
        equal(p, first(p, ker(p, curr), d), images[m % 2], 'tensor image')
        prev = curr

    cups = (units(d), L)  # even/odd on actual representatives
    ranks = []
    for j in (1, 0):
        for step in (1, 2):
            h = (j+step) % 2
            actual = cups[j] if step == 1 else units(d)
            pred = power(p, n, r-2) if step == 1 and j == 0 else units(f)
            check(subset(p, mul(p, actual, images[j]), images[h]), 'actual cup')
            check(subset(p, mul(p, pred, den[j]), den[h]), 'predicted cup')
            out = tuple({**apply(p, actual, block(v, 0, d)),
                         **shift(apply(p, pred, block(v, d, d+f)), d)} for v in G[j])
            check(subset(p, out, G[h]), 'cup graph')
            rank = induced_rank(p, actual, F[j], images[h])
            check(rank == induced_rank(p, pred, num[j], den[h]), 'cup rank')
            if step == 1:
                ranks.append(rank)
            else:
                check(rank == len(F[j])-len(images[j]), 'periodicity')
    check(ranks[0]+(r-1)*ranks[1] <= f, 'block lower bound')
    dims = tuple(len(F[j])-len(images[j]) for j in (1, 0))
    check((dims[1] == f) == (dims+tuple(ranks) == (f, f, f, 0)), 'saturation')
    return dims+tuple(ranks), F, images, cups, tuple(loss), any(delta)


def syzygy(p, r, s, D):
    # Here n=0. F has R-coordinates z^j e_i indexed by i+j*f.
    # F -> M sends z^j e_i to N^j e_i. The section uses z^0.
    f = len(D)
    g = (r-1)*f
    N = expand(D, s)
    proj = expand(tuple(v for j in range(r) for v in power(p, N, j)[:f]), s, f)
    section = expand(units(f), s, r*f)
    Z = expand(tuple(unit(i+f) if i+f < r*f else {} for i in range(r*f)), s)
    # Delete z^0; the inverse on the kernel subtracts section after projection.
    drop = expand(tuple({} for _ in range(f))+units(g), s, g)
    incl = tuple(unit(i+f) for i in range(g))
    for v, w in zip(incl, mul(p, section, mul(p, proj, incl))):
        add(p, v, -1, w)
    inj = expand(incl, s, r*f)
    check(mul(p, proj, section) == units(f*s) and mul(p, drop, inj) == units(g*s),
          'splitting')
    equal(p, inj, ker(p, proj), 'actual kernel')
    check(mul(p, proj, Z) == mul(p, N, proj), 'cover projection')
    E = mul(p, drop, mul(p, Z, incl))
    check(mul(p, inj, expand(E, s)) == mul(p, Z, inj), 'kernel action')
    n = expand(E, 1)
    for i in range(r):
        check(len(basis(p, power(p, n, i))) == (r-1-i)*f, 'reduced syzygy blocks')
    return E, section, Z, inj, drop


def pair(p, r, s, D, expected):
    sig, F, I, cups, loss, _ = test(p, r, s, D)
    check(sig == expected, 'source signature')
    E, section, Z, inj, drop = syzygy(p, r, s, D)
    rev, H, J, next_cups, _, _ = test(p, r, s, E)
    o, e, a, b = sig
    check(rev == (e, o, b, a), 'parity reversal')
    delta = []
    for j in (0, 1):
        lifted = mul(p, power(p, Z, r-1 if j else 1), section)
        c = mul(p, drop, lifted)
        delta.append(c)
        check(mul(p, inj, mul(p, c, F[j])) == mul(p, lifted, F[j]), 'lift differential')
        check(subset(p, mul(p, c, I[j]), J[1-j]), 'connecting descends')
        equal(p, mul(p, c, F[j])+J[1-j], H[1-j], 'connecting onto')
    for j in (0, 1):
        first_path = mul(p, delta[1-j], mul(p, cups[j], F[j]))
        other_path = mul(p, next_cups[1-j], mul(p, delta[j], F[j]))
        # Our chosen section need not commute with N; compare modulo boundaries.
        boundary = expand(E, s)
        if not j:
            boundary = power(p, boundary, r-1)
        for u, v in zip(first_path, other_path):
            add(p, u, -1, v)
        check(subset(p, first_path, boundary), 'connecting cup square')
    return sig, rev, loss


def chain(f, close=False):
    return tuple(unit(f+i+1) for i in range(f-1))+(unit(2*f) if close else {},)


def balanced(f, d):
    return tuple(unit((i+1) % f + f*(((i+1)*d)//f-(i*d)//f)) for i in range(f))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    # D=t J_4, p=r=s=3: J_4^3 is a nonzero obstruction on both parities.
    long_chain = chain(4)
    if parser.parse_args().negative_control:
        test(3, 3, 3, long_chain, negative=True)
        sys.exit(2)
    cases = [
        (3, 3, 3, long_chain, (2, 1, 1, 0)),
        (3, 3, 3, chain(3), (2, 1, 1, 0)),
        (3, 3, 3, chain(3, True), (3, 1, 1, 0)),
        (2, 4, 4, chain(4, True), (4, 1, 1, 0)),
        (2, 4, 2, (unit(1),), (1, 0, 0, 0)),
        (3, 3, 9, (unit(4),), (1, 1, 1, 0)),
        (2, 4, 8, balanced(3, 7), (3, 3, 3, 0)),
        (2, 4, 8, balanced(4, 9), (4, 4, 4, 0)),
    ]
    for i, (p, r, s, D, expected) in enumerate(cases):
        sig, rev, loss = pair(p, r, s, D, expected)
        if i == 0:
            check(loss == (1, 1), 'nonzero Tate obstruction')
        print('PASS p=%d r=%d s=%d f=%d (O,E,a,b)=%s syzygy=%s' %
              (p, r, s, len(D), sig, rev))
    # A full r-block plus an isolated odd defect. Perturbing the lift
    # changes K itself, not its maps on the two Tate quotients.
    mixed = (unit(1), unit(2), {}, unit(11))
    sig, _, _, _, _, changed = test(3, 3, 3, mixed)
    check(changed and sig == (1, 0, 0, 0), 'lift perturbation')
    print('PASS %d modules, tensor degrees 1..%d, lift changes, cup graphs, '
          '%d connecting pairs' % (2*len(cases)+1, STOP, len(cases)))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
