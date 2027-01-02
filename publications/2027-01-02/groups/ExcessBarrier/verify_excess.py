#!/usr/bin/env python3
"""Finite controls over F_2, not a general proof.

D is a square matrix of polynomial columns, with coefficient of t^i
encoded by bit i. Compute minors exactly by exterior multiplication,
not by the lattice bound. Cross-check their Smith data by expanding
all t-layers for selected truncations. Compute the signature using
FreeSaturation Theorem 2.1, not by recomputing group cohomology.
"""
import argparse
import sys
from itertools import combinations, product
from math import inf


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def times(a, b):
    result = 0
    while a:
        lo = a & -a
        result ^= b << (lo.bit_length() - 1)
        a ^= lo
    return result


def compose(A, B):
    columns = []
    for w in B:
        col = [0] * len(A)
        for x, v in zip(w, A):
            if x:
                for j, y in enumerate(v):
                    col[j] ^= times(x, y)
        columns.append(tuple(col))
    return tuple(columns)


def power(A, e):
    if e == 1:
        return A
    H = power(A, e // 2)
    C = compose(H, H)
    return compose(C, A) if e & 1 else C


def ord_t(a):
    return (a & -a).bit_length() - 1 if a else inf


def smith(A):
    """Min valuation in each minor size, then differences (infinity if zero)."""
    f = len(A)
    nu, exps = [0], []
    for k in range(1, f + 1):
        best = inf
        for cols in combinations(A, k):
            wedge = {0: 1}
            for v in cols:
                new = {}
                for mask, z in wedge.items():
                    if not z:
                        continue
                    for j, y in enumerate(v):
                        bit = 1 << j
                        if y and not (mask & bit):
                            # Exterior signs coincide in characteristic two.
                            key = mask | bit
                            new[key] = new.get(key, 0) ^ times(z, y)
                wedge = new
            for y in wedge.values():
                best = min(best, ord_t(y))
        exps.append(best - nu[-1] if best < inf else inf)
        nu.append(best)
    check(sorted(exps) == exps, 'unordered Smith exponents')
    return nu, exps


def reduce_cols(cols):
    """F_2 elimination, returning image basis and kernel generators."""
    pivots, kernel = {}, []
    for i, v in enumerate(cols):
        tag = 1 << i
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v, tag
                break
            x, y = pivots[j]
            v ^= x
            tag ^= y
        else:
            kernel.append(tag)
    return [x for x, y in pivots.values()], kernel


def basis(cols):
    return reduce_cols(cols)[0]


def rank(cols):
    return len(basis(cols))


def layer(A, d):
    return [sum(((x >> d) & 1) << i for i, x in enumerate(v)) for v in A]


def truncated(A, s, exps):
    """Return image length and reduction of the actual kernel modulo t."""
    f = len(A)
    packed = [0] * f
    for d in range(s):
        for i, v in enumerate(layer(A, d)):
            packed[i] |= v << (d * f)
    mask = (1 << (s * f)) - 1
    image, ker = reduce_cols((v << (j * f)) & mask for j in range(s) for v in packed)
    den = basis(w & ((1 << f) - 1) for w in ker)
    check(len(image) == sum(max(0, s - e) for e in exps), 'Smith image length')
    check(len(den) == sum(e >= s for e in exps), 'Smith kernel reduction')
    return len(image), den


def numerator(A, B, K):
    # Project solutions of Av=0 and Kv=Bu to v.
    f = len(A)
    cols = [x | (y << f) for x, y in zip(A, K)] + [v << f for v in B]
    return basis(v & ((1 << f) - 1) for v in reduce_cols(cols)[1])


def apply(A, v):
    y = 0
    while v:
        bit = v & -v
        y ^= A[bit.bit_length() - 1]
        v ^= bit
    return y


def signature(D, X, L, K, WD, WX):
    n, x, z = (layer(A, 0) for A in (D, X, L))
    O, E = numerator(n, x, K), numerator(x, n, K)
    for U, W in ((O, WD), (E, WX), (E, O), (WX, WD),
                 (O, [apply(z, v) for v in E]), (WD, [apply(z, v) for v in WX])):
        check(rank(U + W) == len(U), 'quotient or induced map')
    return (len(O) - len(WD), len(E) - len(WX), rank(O + WX) - len(WX),
            rank([apply(z, v) for v in E] + WD) - len(WD))


def lattice(nu, q, m, B, corrupt=False):
    f = len(nu) - 1
    b, j = divmod(m, f)
    for k in range(1, f + 1):
        h = f - k
        # False control: allow only one copy of B, regardless of codimension.
        loss = min(k, h, 1) if corrupt else min(k, h)
        low = b*k + max(0, j-h) - loss*B
        val = nu[k] - q*m*k
        check(val >= low, f'm={m} k={k}: minor valuation {val} below {low}')
        check(low >= m - (b+1+B)*h, 'coarser minor estimate')


def inspect(D, r, q, corrupt=False):
    """Use only the nilpotent-reduction sector; no claim to test splitting."""
    f, s = len(D), q*r
    R = power(D, r)
    if any(x & ((1 << s)-1) for v in R for x in v):
        return None
    K = layer(R, s)
    rows = K
    for _ in range(f-1):
        rows = [apply(K, v) for v in rows]
    if any(rows):
        return None
    L = power(D, r-2)
    X = compose(D, L)
    check(compose(D, X) == R, 'power mismatch')
    nu, d = smith(D)
    nx, dx = smith(X)
    B = sum(max(0, q-e) for e in d)
    check(B == truncated(D, q, d)[0], 'pole mass')
    for A, m, vals in ((D, 1, nu), (L, r-2, smith(L)[0]), (X, r-1, nx),
                       (R, r, smith(R)[0])):
        lattice(vals, q, m, B, corrupt)
        check(all(ord_t(x) >= q*m-B for v in A for x in v), 'power denominator')
    WD, WX = truncated(D, s, d)[1], truncated(X, s, dx)[1]
    sig = signature(D, X, L, K, WD, WX)
    g = min(sig[:2])
    if g and f < r:
        h = f-g
        check(rank(K) <= h and dx[g-1] < s, 'obstruction bounds')
        check(truncated(D, 2, d)[0] <= 2*h+rank(K), 'two-layer length')
        check(B <= (q-2)*f + 3*h, 'mass bound')
        check(nx[g] - q*(r-1)*g <= (q-1)*g, 'minor upper bound')
        check(r-1-(q-1)*g <= ((r-1)//f + 1 + B)*h, 'excess bound')
        check(r <= q*f*(h+1), 'multiplicity obstruction')
        if q == 2:
            check(r-1-g <= (5*h+2)*h, 'square-root bound')
    return sig, B, rank(layer(D, 0)), rank(K), d[-1] == inf


def arrows(f, pairs):
    return tuple(tuple((1 << w) if i == j else 0 for i in range(f))
                 for j, w in pairs)


def cycle(weights):
    f = len(weights)
    return arrows(f, [((i+1) % f, w) for i, w in enumerate(weights)])


def tail(m, h, d):
    return arrows(m+h, [((i+1) % m, d if i == m-1 else 0) for i in range(m)]
                  + [(i+1 if i+1 < m+h else 0, int(i == m)) for i in range(m, m+h)])


def conjugate(D):
    # Unimodular transvections with polynomial entries, self-inverse over F_2.
    f = len(D)
    for i in range(f):
        U = [list(v) for v in arrows(f, [(j, 0) for j in range(f)])]
        U[i][(i+1) % f] = 3
        D = compose(U, compose(D, U))
    return D


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    sharp = cycle([2, 0, 2, 5])
    check(inspect(sharp, 4, 2, args.negative_control) is not None, 'sharp example')
    if args.negative_control:
        raise RuntimeError('negative control unexpectedly passed')
    total = accepted = singular = mixed = pure = 0
    for a, b, c, d in product(range(16), repeat=4):
        total += 1
        result = inspect(((a, b), (c, d)), 4, 2)
        if result is None:
            continue
        sig, B, rn, rk, degenerate = result
        accepted += 1
        singular += degenerate
        mixed += int(bool((a and b) or (c and d)))
        g = sig[0]
        pure += int(g > 0 and sig == (g, g, g, 0))
    print('F2[t] 2x2 degree <4, r=4 q=2:', total, 'admissible:', accepted,
          'singular:', singular, 'mixed-column:', mixed, 'pure-positive:', pure)
    cases = [(4, 2, cycle([2, 2, 3]), 3), (8, 2, tail(3, 2, 8), 1),
             (16, 2, tail(3, 1, 7), 1), (8, 4, cycle([4, 4, 5]), 3)]
    for r, q, D, g in cases:
        results = [inspect(A, r, q) for A in (D, conjugate(D))]
        check(results[0] is not None and results[0] == results[1], 'basis change')
        sig, B, rn, rk, singular = results[0]
        check(sig == (g, g, g, 0), 'pure forward example')
        print('r,q,f=', (r, q, len(D)), 'O,E,a,b=', sig, 'B,n-rank,K-rank=', (B, rn, rk),
              'singular=', singular)
    print('PASS: sharp-loss case, admissible lifts and pure examples with conjugates')


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
