#!/usr/bin/env python3
"""Finite prime-field replay for Q-free coefficients and actual syzygies.

Sparse elimination, tensor, obstruction and cover checks adapted from
FreeSaturation/coeff.py. Lattice tests use truncated power series.
Coordinate i + f*j means t^j e_i on a free module of rank f over k[t]/t^s.
The obstruction calculation uses one extra t-layer. Separately compute the
restriction image from signed total cocycles. Test the graph of x -> v mod t
where tx = Av, its compatibility with both cups, and connecting isomorphisms.
These are finite controls, not a proof of universal assertions.
"""
import argparse
from itertools import product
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
    num, den, G, F, images, loss = {}, {}, {}, {}, {}, []
    for j, (A, B) in enumerate(((X, N), (N, X))):
        a, b = expand(A[:f], 1), expand(B[:f], 1)
        check(subset(p, mul(p, delta, ker(p, a)), b), 'Tate lift independence')
        den[j] = first(p, ker(p, A), f)
        loss.append(induced_rank(p, K, ker(p, a), b))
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


def cycle(weights):
    m = len(weights)
    return tuple(unit((i+1) % m + w*m) for i, w in enumerate(weights))


def diagonal(weights):
    m = len(weights)
    return tuple(unit(i + w*m) for i, w in enumerate(weights))


def price_data(p, r, s, P, C):
    """Test the lattice inclusions modulo t^(x+1), independently of D."""
    m, x = len(C), s-r
    L = mul(p, expand(P, x+1), expand(C, x+1))
    A = mul(p, power(p, L, r-2), expand(P, x+1))
    B = mul(p, L, A)
    soc = tuple(unit(i+x*m) for i in range(m))
    lower = subset(p, soc, A)
    upper = subset(p, B, soc)
    h = m-len(basis(p, expand(C, 1)))
    g = m-len(basis(p, B)) if upper else None
    return lower, upper, h, g


def complete(p, s, P, C, padding=0):
    """V=[C | minimal supplement | 0]; construct D=t F P V."""
    m = len(C)
    span = basis(p, expand(C, 1))
    V = C
    for col in units(m):
        if not subset(p, (col,), span):
            span += (col,)
            V += (col,)
    V += tuple({} for _ in range(padding))
    f = len(V)
    check(len(basis(p, expand(V, 1, m))) == m, 'completion not onto')
    PV = mul(p, expand(P, s), V)
    return tuple({(i//m+1)*f+i % m: a for i, a in col.items()} for col in PV)


def mu(p, A, f):
    # Rank of the image modulo t times itself in expanded coordinates.
    return len(basis(p, A))-len(basis(p, A[f:]))


def check_data(p, r, s, P, C, padding=0):
    """Compare the lattice decision with the actual ambient power tests."""
    m = len(C)
    lower, upper, h, g = price_data(p, r, s, P, C)
    D = complete(p, s, P, C, padding)
    f = len(D)
    check(f == m+h+padding, 'generator count')
    N = expand(D, s)
    X = power(p, N, r-1)
    check((mu(p, X, f) == m) == lower, 'lower inclusion')
    check((not any(mul(p, N, X))) == upper, 'upper inclusion')
    if lower and upper:
        check(mu(p, N, f) == m, 'retained Smith rank')
        check(m-len(basis(p, obstruction(p, D, s, r))) == g, 'second quotient')
        check((r-2)+max(g-h-padding, 0) <= 2*m*(s//r-1) or not g,
              'determinant bound')
    return D, (g if lower and upper else None)


def grid():
    # Include singular, off-diagonal and higher-valuation inputs.
    Ps = [diagonal(w) for w in ((0, 0), (0, 1), (1, 1), (1, 2), (2, 2))]
    Ps += [({0: 1, 1: 1}, {3: 1}), ({2: 1}, {0: 1, 1: 1})]
    counts = [0, 0, 0, 0]  # neither inclusion, upper only, lower only, both
    good = []
    for P in Ps:
        for code in product(range(-1, 3), repeat=4):
            C = tuple({i+2*w: 1 for i, w in enumerate(code[j:j+2]) if w >= 0}
                      for j in (0, 2))
            lower, upper, _, _ = price_data(2, 4, 8, P, C)
            counts[2*lower+upper] += 1
            D, g = check_data(2, 4, 8, P, C)
            if g:
                check(test(2, 4, 8, D)[0] == (g, g, g, 0), 'grid cohomology')
                good.append(g)
    check(all(counts) and good, 'grid coverage')
    print('PASS binary 2x2 lattice grid: %d inputs, %s; %d positive pair profiles'
          % (sum(counts), tuple(counts), len(good)))
    return len(good)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        P, C = diagonal([0, 0]), cycle([2, 3])
        lower, upper, _, g = price_data(2, 4, 8, P, C)
        check(not lower and upper and g == 2, 'negative data')
        sig = test(2, 4, 8, complete(2, 8, P, C))[0]
        check(sig == (g, g, g, 0), 'false claim: upper inclusion alone suffices')
        sys.exit(2)

    grid_hits = grid()
    cases = pairs = 0
    for r, q in ((4, 2), (8, 2), (16, 2), (8, 4), (32, 4)):
        m = (r-2)//(2*(q-1))
        check(2*(q-1)*m == r-2, 'sharp family parameters')
        for count in range(1, m+1):
            weights = [r//2-count+1]+[1]*(count-1)+[0]*(m-count)
            D, g = check_data(2, r, q*r, diagonal([0]*m), cycle(weights))
            check(g == count and len(D) == m+g, 'sharp family')
            sig = (g, g, g, 0)
            if r <= 8 and q == 2:
                pair(2, r, r*q, D, sig)
                pairs += 1
            else:
                check(test(2, r, q*r, D)[0] == sig, 'sharp profile')
            cases += 1
        print('PASS lattice r=%d q=%d m=%d g=1..%d' % (r, q, m, m))

    # Nontrivial Gamma: r=9, q=3, m=r-1, D=t^2 C0 with C0^m=t^r I.
    # Choose P=t C0 and C=I, then append one zero column in V.
    for count in (1, 4, 8):
        weights = [9-count+1]+[1]*(count-1)+[0]*(8-count)
        P = cycle([w+1 for w in weights])
        D, g = check_data(3, 9, 27, P, units(8), padding=1)
        check(g == count and len(D) == 9 and test(3, 9, 27, D)[0] == (g, g, g, 0),
              'ternary padded lattice')
        cases += 1
    print('PASS ternary r=9 q=3 m=8 g=1,4,8 with padding')

    # Below the growth threshold: a unit component, a nilpotent
    # component and a mixture. The first and last can have X nonzero.
    for r, D in ((16, cycle([2])), (16, cycle([0, 5])),
                 (32, (unit(1), unit(15), unit(8)))):
        check(2*len(D)**2 < r, 'growth range')
        check(test(2, r, 2*r, D)[0][1] == 0, 'growth barrier')
        cases += 1
    print('PASS 3 subthreshold modules with zero even defect')

    # Cycle with one exceptional edge and an incoming tail, first
    # tail arrow weighted by t. The special fibre has two blocks.
    for p, r, m in ((2, 8, 2), (2, 16, 3), (2, 64, 7),
                    (3, 27, 5), (3, 27, 6), (3, 81, 8), (5, 25, 4)):
        q = p
        ell = (r-1)//m
        h = r-ell*m
        delta = (q*h+ell-1)//ell
        d = q*m+delta
        f = m+h
        check(1+(ell-1)*d < q*r <= ell*d, 'tail valuation conditions')
        D = tuple(unit(i+1) for i in range(m-1))+(unit(d*f),)
        D += tuple(unit((i+1) % f + (f if i == m else 0)) for i in range(m, f))
        sig = test(p, r, q*r, D)[0]
        check(sig == (1, 1, 1, 0), 'mixed reduction')
        n = expand(D, 1)
        for j in range(1, f):
            check(len(basis(p, power(p, n, j))) == f-1-j, 'tail Jordan type')
        print('PASS tail p=%d r=%d s=%d f=%d m=%d h=%d delta=%d signature=%s'
              % (p, r, q*r, f, m, h, delta, sig))
        cases += 1
    print('PASS %d modules, signed tensor degrees 1..%d, %d connecting pairs'
          % (grid_hits+cases+pairs, STOP, pairs))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
