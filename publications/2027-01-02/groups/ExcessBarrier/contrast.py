#!/usr/bin/env python3
"""Finite exact path and obstruction checks for larger-ratio contrast.

For monomial matrices Smith/kernel reduction data follow by grouping
columns with common target and minimal exponent. We independently
compute path powers by repeated squaring and evaluate FS Theorem 2.1.
No enumeration or asymptotic proof is claimed for general matrices.
"""
import argparse
import sys


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def compose(A, B):
    return tuple((A[j][0], A[j][1] + e) for j, e in B)


def power(A, n):
    B = tuple((j, 0) for j in range(len(A)))
    while n:
        if n % 2:
            B = compose(A, B)
        n //= 2
        if n:
            A = compose(A, A)
    return B


def reduced_kernel(A, s):
    # Coordinate generators suffice for all cases here: check no tie
    # at a minimum exponent <s, then every nonminimal column has an
    # exact kernel lift with the compensating constant coefficient 0.
    minimum = {}
    for i, (j, e) in enumerate(A):
        if e >= s:
            continue
        if j not in minimum or minimum[j][0] > e:
            minimum[j] = e, [i]
        elif minimum[j][0] == e:
            minimum[j][1].append(i)
    check(all(len(v) == 1 for e, v in minimum.values()), 'tied row minima')
    return set(range(len(A))) - {v[0] for e, v in minimum.values()}


def replay(q, a, m, W, d, L, corrupt=False, periodic=False):
    r, b = a*m+W+1, 2 if periodic else a-d*W
    s, f, g = q*r, m+L+W-1, m-W+L
    check(q >= 3 and a >= q and m >= max(2*q, W+1) and 1 <= L <= W
          and d+1 <= b <= q-1, 'parameter hypotheses')
    def weight(i):
        return q-(int(i % W != 0) if periodic else d)
    heavy = q*m+1-sum(weight(i) for i in range(1,m))
    A = [((i+1)%m, heavy if i == 0 else weight(i)) for i in range(m)]
    bad = {i % m for i in range(1-W, 1)}
    z = set(range(m, m+L))
    y = set(range(m+L, f))
    A += [(i+1 if i < m+L-1 else 1, weight(i-(m+L-1))) for i in sorted(z)]
    A += [((i+1)%m, 0) for i in range(1-W, 0)]
    if corrupt:
        # A single extra unit of weight on replacement entrance.
        # It changes exactly one restored X-column at b=q-1.
        A[m] = A[m][0], A[m][1] + 1
    A = tuple(A)
    check(len(A) == f and all(0 <= e < s for _, e in A), 'lift weights')
    X, R = power(A, r-1), power(A, r)
    check(compose(A, X) == R, 'power identity')
    check(all(e >= s+1 for _, e in R), 'nonzero K0')
    # K0=0, n^2=0 implies both FS numerators are ker(n), V,
    # and arrows identity and n^(r-2)=0. n image and kernel have
    # coordinate bases because nonzero columns mod t have distinct rows.
    zero = {i for i, (_, e) in enumerate(A) if e == 0}
    check(len({A[i][0] for i in zero}) == len(zero), 'rank(n)')
    check(all(A[i][0] not in zero for i in zero), 'n^2')
    live = {i for i, (_, e) in enumerate(X) if e < s}
    expected = (set(range(m))-bad) | z
    check(live == expected, f'live X columns: expected {len(expected)}, found {len(live)}')
    check(len({X[i][0] for i in live}) == g, 'distinct X targets')
    WN, WX = reduced_kernel(A, s), reduced_kernel(X, s)
    check(WN == bad and WX == bad | y, 'actual kernel reductions')
    O, E = set(range(f))-zero, set(range(f))
    check(WN <= O and WX <= E and WN <= WX, 'nested quotients')
    sig = tuple((len(O-WN), len(E-WX), len(O-WX), 0))
    check(sig == (g, g, g, 0), 'signature')
    check(0 < f-g == 2*W-1 and (q-1)*g < r-1, 'price interval')
    return r, f, g, sig


def prime_power_base(q):
    for p in range(2, q+1):
        if q % p == 0:
            n = q
            while n % p == 0:
                n //= p
            check(n == 1, 'prime-power ratio')
            return p


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--negative-control', action='store_true')
    args = p.parse_args()
    if args.negative_control:
        replay(4, 5, 8, 1, 2, 1, True)
        raise RuntimeError('negative control unexpectedly passed')
    counts = [0, 0, 0]
    for q in (3, 4, 5, 7, 8, 9, 16, 25, 27):
        base = prime_power_base(q)
        r = q
        while r <= 8192:
            r *= base
            # Part 1: arbitrary L gives an entire interval of g.
            a = q
            while a*a <= r:
                W, d = a-1, 1
                m = r//a-1
                if m >= max(2*q, W+1):
                    # Exhaust all L for a=q; sample the two endpoints
                    # and midpoint of the interval for larger divisors.
                    choices = range(1,W+1) if a == q else sorted({1, (W+1)//2, W})
                    for L in choices:
                        rr, f, g, _ = replay(q, a, m, W, d, L, periodic=True)
                        check(rr == r and g == r//a-a+L and f-g == 2*a-3, 'interval')
                        counts[0] += 1
                a *= base
            # Part 2: several fixed rational densities per q.
            for a in range(q, 2*q+2):
                if r % a != a-1:
                    continue
                W, d = a-2, 1
                m = r//a
                if m >= max(2*q,W+1):
                    rr, f, g, _ = replay(q, a, m, W, d, W)
                    check(rr == r and g == r//a and f-g == 2*a-5, 'dense contrast')
                    counts[1] += 1
            # Part 3: exact excess 1.
            for a in range(q, 2*q-2):
                if r % a != 2:
                    continue
                m = r//a
                if m >= 2*q:
                    rr, f, g, _ = replay(q, a, m, 1, a-q+1, 1)
                    check(rr == r and g == r//a and f-g == 1, 'unit excess')
                    counts[2] += 1
            if r*base > 8192:
                break
    check(all(counts), 'missing examples')
    print('PASS: prime-power larger-ratio cases by contrast family:', *counts)
    print('Checked actual untruncated path powers, K0=0, W_N and W_X, both FS arrows')


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
