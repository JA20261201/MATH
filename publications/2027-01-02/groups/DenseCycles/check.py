#!/usr/bin/env python3
"""Exact finite controls for the dense-interval cycle, not a general proof.

All instances satisfy the parameter hypotheses. Monomial powers are
calculated by composition, independently of the window expressions.
Kernel reductions are over F_p[t]/(t^s); obstruction and arrow spaces
use prime-field elimination and FreeSaturation Theorem 2.1. Two cases
also expand every t-layer, replay the signed tensor complex through
degree 6 (p=2) or 3 (p=3) and compare the cups and kernel reductions. No asymptotic
conclusion or global optimality follows from these examples.

Elimination and signed tensor checks adapted from SharedCycles/coeff.py.
Index i+f*j encodes t^j e_i.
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


STOP = {2: 6, 3: 3}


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
    for m in range(1, STOP[p]+1):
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


def replay(p, q, r, ell, m, a, tensor=False, corrupt=False):
    check(p in (2, 3, 5, 7) and q >= 2 and r >= 3 and
          prime_power(q, p) and prime_power(r, p), 'orders')
    s = q*r
    W, L = ell*m-r, m-a
    check(ell >= 2 and W >= 2 and L >= 2*W+4 and a > 2*W+2, 'spacing')
    lam, J = ell+q*W, q*L-(a//W)*(ell-1)-1
    check(1 <= J < lam, 'residual weight')
    g, j = a-W-1, a+W+1
    w = [q if i < a else 0 for i in range(m)]
    for i in range(W-1, a, W):
        w[i] += ell-1
    w[0] += 1
    w[a-1] += 1
    w[j] = J
    if corrupt:
        # Preserve total and support but lose the exit correction.
        check(J+1 < lam, 'negative-control setup')
        w[a-1] -= 1
        w[j] += 1
    check(sum(w) == q*m+1 and ell*sum(w) == s+lam and max(w) < s, 'weights')
    I = (*range(W), j)
    D = tuple(((i+1) % m, z) for i, z in enumerate(w))
    D += tuple(((i+1) % m, 0) for i in I)
    f = len(D)
    check(f == m+W+1 == g+L+2*W+2, 'free rank')

    def window(i, h):
        return sum(w[(i-b) % m] for b in range(1, h+1))

    H, X, P = (paths(D, k) for k in (r-2, r-1, r))
    check(compose(D, H) == X and compose(X, D) == P, 'path powers')
    check(all(z >= s for i, z in P), 'nilpotence')
    for i in range(m):
        u, v = window(i, W), window(i, W+1)
        check(P[i] == ((i-W) % m, s+lam-u) and
              X[i] == ((i-W-1) % m, s+lam-v), 'cycle paths')
        check(u <= lam and (v > lam) == (W+1 <= i <= a), 'window bounds')
        if W < i < a:
            check(u == lam-1, 'interior window')
    for k, i in enumerate(I):
        u = window(i+1, W+2)
        check(X[m+k] == ((i-W-1) % m, s+lam-u) and u <= lam, 'attached paths')
    heads = set(range(W+1, a+1))
    actual = {k: i for k, (i, z) in enumerate(X) if z < s}
    check(actual == {k: k-W-1 for k in heads}, 'surviving X columns')
    n, x, h, K = layer(D, 0), layer(X, 0), layer(H, 0), layer(P, s)
    check(any(n) and not any(x) and power(p, n, r-2) == h and
          mul(p, n, h) == x and mul(p, K, n) == mul(p, n, K), 'reduced powers')
    den = {1: reductions(p, D, s), 0: reductions(p, X, s)}
    equal(p, den[1], tuple(unit(i) for i in I), 'W_N')
    equal(p, den[0], tuple(unit(i) for i in range(f) if i not in heads), 'W_X')
    Y = tuple(unit(i) for i in range(W+1, a))
    equal(p, ker(p, n), den[1]+Y+(unit(W),), 'ker n')
    check(K[W] == unit(0) and not subset(p, (K[W],), x), 'entrance correction')
    check(subset(p, mul(p, K, den[0]), n), 'K(W_X) in im n')
    num = {}
    for k, A, B in ((1, n, x), (0, x, n)):
        # Project solutions of A v=0 and K v+B u=0 to v.
        cols = tuple({**b, **shift(c, f)} for b, c in zip(A, K))
        num[k] = first(p, ker(p, cols+tuple(shift(b, f) for b in B)), f)
        check(subset(p, den[k], num[k]), 'quotient')
    odd, even = (len(num[k])-len(den[k]) for k in (1, 0))
    check(even == g, f'exit correction: expected E={g}, found E={even}')
    check(K[a] == unit(a-W) and not subset(p, (K[a],), n), 'exit obstruction')
    check({i for i in range(m) if K[i]} == {W, a}, 'cycle obstruction support')
    for k in (1, 0):
        equal(p, num[k], den[k]+Y, 'obstruction numerator')
    ranks = []
    for k, C in ((1, units(f)), (0, h)):
        check(subset(p, mul(p, C, den[k]), den[1-k]) and
              subset(p, mul(p, C, num[k]), num[1-k]), 'induced arrow')
        ranks.append(induced_rank(p, C, num[k], den[1-k]))
    sig = (odd, even, *ranks)
    check(sig == (g, g, g, 0), 'signature')
    if tensor:
        packed = tuple(unit(i+z*f) for i, z in D)
        direct, kernels, K2 = test(p, r, s, packed)
        check(sig == direct and K2 == K, 'expanded control')
        for k in (1, 0):
            equal(p, den[k], kernels[k], 'expanded kernel reductions')
    return W, J, f, sig, len(basis(p, K))


# p, q, r, ell, m, a
CASES = ((2, 2, 1024, 9, 115, 77), (2, 2, 64, 2, 33, 25),
         (2, 4, 128, 5, 26, 17), (2, 4, 256, 10, 26, 14),
         (3, 3, 243, 2, 123, 110), (3, 9, 243, 7, 35, 26),
         (5, 5, 625, 19, 33, 11), (7, 7, 343, 2, 173, 163))
TENSOR = ((2, 2, 64, 3, 22, 14), (3, 3, 243, 8, 31, 17))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    if args.negative_control:
        replay(*CASES[0], corrupt=True)
        raise RuntimeError('negative control unexpectedly passed')
    for case in CASES+TENSOR:
        W, J, f, sig, rank = replay(*case, tensor=case in TENSOR)
        mode = 'tensor' if case in TENSOR else 'paths'
        print(mode, 'p,q,r,ell,m,a=', case, 'W,J,f=', (W, J, f),
              'O,E,a,b=', sig, 'rankK=', rank)
    print('PASS:', len(CASES)+len(TENSOR), 'theorem cases including',
          len(TENSOR), 'signed tensor controls; degree by p:', STOP)


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
