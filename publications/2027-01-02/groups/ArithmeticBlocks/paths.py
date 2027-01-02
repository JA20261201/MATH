#!/usr/bin/env python3
"""Exact finite tests of the shifted cycle and its replacement columns.

Use the untruncated monomial lift to compute both matrix powers by
squaring. Check reduction of actual kernel lifts and evaluate both
arrows via FreeSaturation, Theorem 2.1. Not a cohomology recomputation.
"""
import argparse
from math import gcd
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


def product(A, B):
    # Column i is t^e times basis vector j, encoded as (j,e).
    return [(A[j][0], A[j][1] + e) for j, e in B]


def power(A, n):
    out = [(i, 0) for i in range(len(A))]
    while n:
        if n & 1:
            out = product(A, out)
        n //= 2
        if n:
            A = product(A, A)
    return out


def reduced_kernel(A, s):
    # Each nonzero row has a unique minimum. At that degree the pivot
    # coefficient must vanish modulo t. Lift each remaining basis
    # vector either unchanged or by subtracting t^gap times the pivot.
    pivot = {}
    for i, (j, e) in enumerate(A):
        if e < s and (j not in pivot or e < A[pivot[j]][1]):
            pivot[j] = i
    kernel = set(range(len(A))) - set(pivot.values())
    for i in kernel:
        j, e = A[i]
        if e < s:
            u = pivot[j]
            gap = e - A[u][1]
            check(0 < gap < s, 'row minimum not unique')
            image = (A[u][0], A[u][1] + gap)
            check(image == A[i], 'kernel lift did not cancel')
    return kernel


def replay(q, r, a, b, m, W, L, corrupt=False):
    check(q >= 3 and a >= q and a > 2*b > 0 and gcd(b, m) == 1
          and (r-1)*b == a*m+W and m > W+b and W >= a-2*b
          and min(b,W) <= L <= W and (a-2*b)*m > (2*q+5)*W*b,
          'shift hypotheses')
    s = q*r
    g = m-W+L
    f = m+L+max(W-b, 0)
    inv = pow(b, -1, m)
    scale = W*b
    slope = (a-2*b)*m+W

    def potential(j):
        # Return m times the potential. Negative j represents a primed
        # position j+m: subtracting m shifts the lower endpoint by D.
        lower = -slope*j
        first = -((-lower)//scale)
        value = first + (-j*inv-first) % m
        check(lower <= value*scale < lower + m*scale, 'potential interval')
        check((b*value+j) % m == 0, 'potential residue')
        return value

    # Indices 0..m-1 are cycle columns; m..m+L-1 are replacements.
    U = [potential(j) for j in range(m)] + [potential(j) for j in range(-L,0)]
    A = []
    origins = []
    for i in range(m+L):
        j = i if i < m else i-L
        target = (j+b) % m
        if i >= m and j+b < m:
            target += L
        shift, rem = divmod(1+U[target]-U[i], m)
        check(rem == 0 and q-1 <= q+shift < s, 'edge exponent')
        # Check rounding against the real step, scaled by W*b.
        ideal = -(a-2*b)*b + (slope if i < m and j+b >= m else 0)
        check(abs(scale*shift-ideal) < scale, 'edge rounding')
        A.append((target, q+shift))
        origins.append(j)
    for j in range(m-W, m-b):
        A.append((j+b, 0))
        origins.append(j)
    check(len(A) == f and sum(e for _, e in A[:m]) == q*m+1, 'cycle total')
    if corrupt:
        # Increase only the first replacement edge after construction.
        A[m] = (A[m][0], A[m][1]+1)

    X = power(A, r-1)
    R = power(A, r)
    check(product(A, X) == R and all(e > s for _, e in R), 'power or K0')
    bad = set(range(m-W, m))
    z = set(range(m, m+L))
    y = set(range(m+L, f))
    live = {i for i, (_, e) in enumerate(X) if e < s}
    check(live == set(range(m-W)) | z,
          f'wrong surviving columns: expected {g}, found {len(live)}')
    check(len({X[i][0] for i in live}) == g, 'collision of surviving columns')
    for i, (target, e) in enumerate(X):
        check(target == (origins[i]+W) % m, 'penultimate target')
        value = e-q*(r-1)
        if i in live:
            check(value == 2, 'surviving exponent')
        elif i in bad:
            check(abs((value-2)*scale-slope) < scale, 'exceptional exponent')
        else:
            j = origins[i]
            check(value >= q and e == X[j][1]-A[j][1], 'unit input')

    # Here n^2=0, r>=4, K0=0. The two numerators are ker n and the
    # entire special fibre. The arrows are induced by 1 and n^(r-2).
    units = {i for i, (_, e) in enumerate(A) if e == 0}
    check(units == y and len({A[i][0] for i in units}) == len(units), 'rank n')
    check(r >= 4 and all(A[i][0] not in units for i in units), 'n^2')
    WN = reduced_kernel(A, s)
    WX = reduced_kernel(X, s)
    check(WN == bad and WX == bad | y, 'kernel reductions')
    V = set(range(f))
    odd = V-units
    check(WN <= odd and WN <= WX, 'quotients')
    signature = len(odd-WN), len(V-WX), len(odd-WX), 0
    check(signature == (g,g,g,0), 'parities and arrows')
    check(f-g == 2*W-min(b,W), 'excess')


def cases():
    # q and r are powers of the same prime. Exhaust the indicated box
    # in q,r,a,b,m and try both legal endpoints and a midpoint of L.
    for q, p in ((3,3), (4,2), (5,5), (7,7), (8,2), (9,3), (16,2)):
        r = p
        while r <= 4096:
            for b in range(1,10):
                for a in range(max(2*b+1, q), 41):
                    for m in range(min(150, ((r-1)*b-1)//a), 0, -1):
                        W = (r-1)*b-a*m
                        if m <= W+b or (a-2*b)*m <= (2*q+5)*W*b:
                            break
                        if W >= a-2*b and gcd(m,b) == 1:
                            for L in sorted({min(b,W), W, (min(b,W)+W)//2}):
                                yield q, r, a, b, m, W, L
            r *= p


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        replay(3,243,9,2,53,7,2,corrupt=True)
        raise RuntimeError('negative control unexpectedly passed')
    total = shifted = short = equal = long = chain = 0
    for q, r, a, b, m, W, L in cases():
        replay(q,r,a,b,m,W,L)
        total += 1
        shifted += b > 1
        short += W < b
        equal += W == b
        long += W > b
        chain += L > b
    check(min(shifted,short,equal,long,chain) > 0, 'missing boundary tests')
    print(f'PASS: {total} path tests; b>1: {shifted}; L>b: {chain}')
    print(f'W<b: {short}; W=b: {equal}; W>b: {long}')
    print('Checked integral powers, actual kernel reductions and FS signature')


if __name__ == '__main__':
    try:
        main()
    except ValueError as err:
        print('FAIL:', err, file=sys.stderr)
        sys.exit(1)
