#!/usr/bin/env python3
"""Finite checks for the shared-cycle construction; not a general proof.

Large cases use exact monomial paths and rowwise kernel lifting, followed
by prime-field elimination on M/tM and the obstruction formulas of
FreeSaturation Thm 2.1. Small controls additionally expand all t-layers,
compute signed tensor cocycles through degree 6 and compare the two cups.
For those controls only, vary the weight total and residual position
(verify the window identities directly); the price theorem is not used.
No test here establishes an asymptotic statement or a global optimum.

Sparse elimination and tensor replay adapted from the FreePrices replay
and FreeSaturation/coeff.py. Index i+f*j encodes t^j e_i.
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
    while k:
        if k & 1:
            B = mul(p, A, B)
        k >>= 1
        if k:
            A = mul(p, A, A)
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
    result = power(p, lifted, r)[:f]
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


def test(p, r, s, D):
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
    num, den, G, F, images = {}, {}, {}, {}, {}
    for j, (A, B) in enumerate(((X, N), (N, X))):
        a, b = expand(A[:f], 1), expand(B[:f], 1)
        check(subset(p, mul(p, delta, ker(p, a)), b), 'Tate lift independence')
        den[j] = first(p, ker(p, A), f)
        cols = tuple({**u, **shift(v, f)} for u, v in zip(a, K))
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
    if s % r == 0 and s >= 2*r and dims[1]:
        check((s//r)*f*f >= r, 'growth obstruction')
    return dims+tuple(ranks), den, K


def compose(A, B):
    # Each column contains one monomial with coefficient 1.
    return tuple((A[i][0], A[i][1]+z) for i, z in B)


def paths(D, exponent):
    result = tuple((i, 0) for i in range(len(D)))
    while exponent:
        if exponent & 1:
            result = compose(D, result)
        exponent >>= 1
        D = compose(D, D)
    return result


def reductions(p, A, s):
    """Image in V of the actual kernel over F_p[t]/t^s, not ker(A mod t).

    Group columns by target row. In each row with minimum exponent z<s,
    the coefficients at exponent z must sum to zero mod t. Conversely
    constants satisfying this equation cancel the lowest terms exactly;
    a column of higher exponent h<s can be canceled against any minimum
    column with multiplier -t^(h-z), without changing its reduction.
    Rows do not share columns. This proves sufficiency of the equations.
    """
    low = {}
    for i, z in A:
        low[i] = min(low.get(i, s), z)
    return ker(p, tuple(unit(i) if z == low[i] < s else {} for i, z in A))


def layer(A, z):
    return tuple(unit(i) if h == z else {} for i, h in A)


def prime_power(n, p):
    while n > 1 and n % p == 0:
        n //= p
    return n == 1


def replay(p, q, r, m, g, small=None, corrupt=False):
    check(p in (2, 3, 5, 7) and q >= 2 and r >= 3 and
          prime_power(q, p) and prime_power(r, p), 'orders')
    s = q*r
    ell = (r+m-1)//m
    W = ell*m-r+2
    d, pos = (q*m+1, 2*W+g) if small is None else small
    lam = ell*d-s
    H, J = lam-2*g, d-lam-2*g
    check(g > 0 and W >= g+2 and W+g-2 < pos < m and
          H >= 2 and 0 <= J <= lam, 'parameters')
    if small is None:
        check(m >= 4*W+2*g, 'spacing')
    active = range(W-1, W+g-1)
    w = [0]*m
    for i in (*range(g), *active):
        w[i] = 2
    w[g], w[pos] = H, J
    if corrupt:
        # Preserve total, support and active pack. Break just one of
        # the active windows by moving a unit to the isolated residual.
        check(0 < J < lam, 'negative-control setup')
        w[0] -= 1
        w[pos] += 1
    check(sum(w) == d, 'weight total')
    I = tuple(i for i, z in enumerate(w) if z)
    D = tuple(((i+1) % m, z) for i, z in enumerate(w))
    D += tuple(((i+1) % m, int(i in active)) for i in I)
    f = len(D)
    check(f == m+2*g+1+int(J > 0), 'free rank')
    heads = {m+j: (i+1-W) % m for j, i in enumerate(I) if i in active}
    L, X, P = (paths(D, k) for k in (r-2, r-1, r))
    check(compose(D, L) == X and compose(X, D) == P, 'path powers')
    actual = {j: (i, z) for j, (i, z) in enumerate(X) if z < s}
    check(actual == {j: (i, s-1) for j, i in heads.items()},
          'active columns of D^(r-1) disagree with prediction')
    check(all(z >= s for i, z in P), 'nilpotence')
    for i in range(m):
        a = sum(w[(i-h) % m] for h in range(W))
        check((a == lam+2 if i in active else a <= lam) and
              a-w[(i+1-W) % m] <= lam, 'window')
    n, x, l, K = (layer(D, 0), layer(X, 0), layer(L, 0), layer(P, s))
    check(any(n) and not any(x) and power(p, n, r-2) == l and
          mul(p, n, l) == x and mul(p, K, n) == mul(p, n, K), 'reduced powers')
    Y = tuple(unit(j) for j in heads)
    check(len(Y) == g and not any(mul(p, K, Y)), 'obstruction on heads')
    den = {1: reductions(p, D, s), 0: reductions(p, X, s)}
    equal(p, den[1], tuple(unit(i) for i in I), 'W_N')
    equal(p, den[0], tuple(unit(i) for i in range(f) if i not in heads), 'W_X')
    equal(p, ker(p, n), den[1]+Y, 'ker n')
    num = {}
    for j, A, B in ((1, n, x), (0, x, n)):
        # Project solutions of A v=0 and K v+B u=0 to v.
        cols = tuple({**a, **shift(k, f)} for a, k in zip(A, K))
        num[j] = first(p, ker(p, cols+tuple(shift(b, f) for b in B)), f)
        equal(p, num[j], den[j]+Y, 'obstruction numerator')
    ranks = []
    for j, C in ((1, units(f)), (0, l)):
        check(subset(p, mul(p, C, den[j]), den[1-j]) and
              subset(p, mul(p, C, num[j]), num[1-j]), 'induced arrow')
        ranks.append(induced_rank(p, C, num[j], den[1-j]))
    sig = tuple(len(num[j])-len(den[j]) for j in (1, 0))+tuple(ranks)
    check(sig == (g, g, g, 0), 'signature')
    if small is not None:
        packed = tuple(unit(i+z*f) for i, z in D)
        direct, kernels, obstruction0 = test(p, r, s, packed)
        check(sig == direct and obstruction0 == K, 'expanded control')
        for j in (1, 0):
            equal(p, den[j], kernels[j], 'expanded kernel reductions')
    return f, sig, len(basis(p, K))


CASES = ((2, 2, 512, 19, 1), (2, 2, 1024, 27, 2),
         (2, 2, 2048, 36, 4), (2, 2, 4096, 57, 8),
         (3, 3, 2187, 30, 3), (3, 3, 19683, 98, 12),
         (2, 4, 4096, 54, 5), (3, 9, 19683, 55, 5), (2, 8, 8192, 50, 5),
         (5, 5, 3125, 34, 3), (7, 7, 16807, 57, 8))
SMALL = ((2, 2, 8, 10, 2, (30, 7)), (3, 3, 9, 12, 3, (52, 9)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    if args.negative_control:
        replay(*CASES[1], corrupt=True)
        raise RuntimeError('negative control unexpectedly passed')
    for case in CASES+SMALL:
        f, sig, rank = replay(*case)
        mode = 'tensor' if case in SMALL else 'paths'
        print(mode, 'p,q,r,m,g=', case[:5], 'f=', f, 'O,E,a,b=', sig, 'rankK=', rank)
    print('PASS:', len(CASES), 'theorem cases;', len(SMALL),
          'modified tensor controls through degree', STOP)


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
