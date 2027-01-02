#!/usr/bin/env python3
"""Functional-core finite tests over F_p[t]/t^(qr), monomials of coefficient 1.

Compute the FS special-fibre spaces from actual matrices (not an independent
cohomology calculation), then extract cycles and check the Farey bounds.
No general matrix reduction, asymptotics or novelty is tested.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
import sys


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


# Column i is None or (target, valuation), over the untruncated lift.
def compose(A, B):
    out = []
    for x in B:
        if x is None or A[x[0]] is None:
            out.append(None)
        else:
            j, e = A[x[0]]
            out.append((j, e+x[1]))
    return out


def power(A, n):
    B = [(i, 0) for i in range(len(A))]
    while n:
        if n & 1:
            B = compose(A, B)
        A = compose(A, A)
        n >>= 1
    return B


def rank(rows, p):
    basis = {}
    for support in rows:
        row = dict.fromkeys(support, 1)
        while row:
            i = min(row)
            if i not in basis:
                inv = pow(row[i], -1, p)
                basis[i] = {j: x*inv % p for j, x in row.items()}
                break
            a = row[i]
            for j, x in basis[i].items():
                v = (row.get(j, 0)-a*x) % p
                if v:
                    row[j] = v
                else:
                    row.pop(j, None)
    return len(basis)


def equations(A, limit):
    # Equations cutting out the reduction of ker(A mod t^limit).
    # Each live row forces the sum at all its minimum exponents to vanish.
    # Sufficiency: lift constants, correcting a minimum pivot by minus the
    # higher terms divided by its monomial. Rows have disjoint supports.
    best, rows = {}, {}
    for i, x in enumerate(A):
        if x is None or x[1] >= limit:
            continue
        j, e = x
        if e < best.get(j, limit):
            rows[j], best[j] = [], e
        if e == best[j]:
            rows[j].append(i)
    return rows


def farey(T, q, m, h, counts):
    tau = T-(q-1)*m
    need(1 <= h <= m, 'contractive cycle has no lost column')
    need(tau > 0, 'slope')
    if h == m:
        counts['omitted'] += 1
        return Fraction(), 0
    K = (m-1)//h
    left, right = [], []
    for j in range(1, K+1):
        u, v = divmod(j*T, m)
        need(u-q*v <= (q-1)*j and (q*m+1)*v >= j*tau > 0, 'power window')
        left.append(Fraction(u, j))
        right.append(Fraction(u+1, j))
    lo, hi = max(left), min(right)
    a, b, c, d = lo.numerator, lo.denominator, hi.numerator, hi.denominator
    need(b*c-a*d == 1 and b+d > K and b*d*tau <= (q*m+1)*m, 'Farey bracket')
    A, B = (a, b) if b <= d else (c, d)
    need(abs(A*m-B*T) <= 2*h and B*tau <= 2*h*(q*m+1)
         and A*tau <= 2*h*(q+2)*T, 'local approximation')
    counts['upper' if b > d else 'lower'] += 1
    counts['largeK'] += K >= 10
    return Fraction(B, A), A


def cycles(D):
    done = set()
    for i in range(len(D)):
        path = {}
        while i is not None and i not in done:
            if i in path:
                yield list(path)[path[i]:]
                break
            path[i] = len(path)
            i = D[i][0] if D[i] else None
        done.update(path)


def check(p, q, r, D, counts, corrupt=False):
    f, T, s = len(D), r-1, q*r
    need(0 < (q-1)*f < T and all(x is None or
         (0 <= x[0] < f and 0 <= x[1] < s) for x in D), 'input')
    X, R = power(D, T), power(D, r)
    need(R == compose(D, X) and all(x is None or x[1] >= s for x in R), 'nilpotence')
    n, k = equations(D, 1), equations(R, s+1)
    WN, WX = list(equations(D, s).values()), list(equations(X, s).values())
    # Numerators are the null spaces of these stacked equations.
    # im n is the coordinate subspace indexed by nonzero rows of n.
    O = list(n.values()) + list(k.values())
    E = [row for j, row in k.items() if j not in n]
    ro, re = rank(O, p), rank(E, p)
    need(rank(WN+O+WX, p) == len(WN) and rank(WX+E, p) == len(WX)
         and rank(O+E, p) == ro, 'FS inclusions')
    odd, even = len(WN)-ro, len(WX)-re
    forward = rank(O+WX, p)-ro
    need(0 <= forward <= min(odd, even) and
         not equations(power(D, r-2), 1), 'FS arrows')
    # Test the strongest common dimension lower bound, not just pure pairs.
    G = min(odd, even)
    H = f-G
    need(len(k) <= H and len(WX) >= G, 'FS budget')
    C = list(cycles(D))
    periodic = {i for cycle in C for i in cycle}
    need(set(equations(X, s)) <= periodic and f-len(periodic) <= H, 'trees')
    S, cost, discarded, deficit, kept = Fraction(), 0, 0, 0, 0
    for cycle in C:
        m = len(cycle)
        delta = sum(D[i][1] for i in cycle)-q*m
        need(delta >= 0, 'negative cycle excess')
        if delta == 0 and not corrupt:
            need(all(R[i][1] == s for i in cycle), 'critical cycle')
            discarded += m
            continue
        # Negative control wrongly treats slope equality as contractive.
        h = sum(X[i][1] >= s for i in cycle)
        term, price = farey(T, q, m, h, counts)
        S += term
        cost += price
        deficit += h
        kept += m
    w = f-kept
    need(discarded <= len(k) and w <= 2*H and deficit <= H, 'core budget')
    need(abs(kept-T*S) <= 2*deficit and abs(G-T*S) <= H+w+2*deficit
         and cost*(T-(q-1)*f) <= 2*H*(q+2)*T, 'aggregate approximation')
    counts.update(dict(total=1, positive=G > 0, pure=odd == even == forward > 0,
                       mixed=odd != even, critical=discarded > 0, zero=None in D,
                       ties=any(len(row) > 1 for row in WN+WX),
                       multi=G > 0 and len(C) >= 2, nonzeroK=bool(k)))
    return odd, even, forward


def shift(q, r, a, b, m, W, L):
    # Rounded potential of ArithmeticBlocks, including replacement chains.
    scale, slope = W*b, (a-2*b)*m+W
    inv = pow(b, -1, m)
    def U(j):
        v = -(slope*j//scale)
        return v+(-j*inv-v) % m
    positions = list(range(m))+list(range(-L, 0))
    D = []
    for j in positions:
        target = j+b if j+b < 0 else (j+b) % m
        e, rem = divmod(1+U(target)-U(j), m)
        need(not rem, 'rounding')
        D.append((target % (m+L), q+e))
    return D+[(j+b, 0) for j in range(m-W, m-b)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    counts = Counter()
    if parser.parse_args().negative_control:
        check(3, 3, 9, [(0, 3)], counts, True)
        raise RuntimeError('negative control unexpectedly passed')
    # Exhaust labelled graphs through order 3 for this weight alphabet,
    # retaining exactly the nilpotent ones.
    for f in (1, 2, 3):
        alphabet = [None]+list(product(range(f), (0, 2, 3, 4, 7, 26)))
        for D in product(alphabet, repeat=f):
            if all(x is None or x[1] >= 27 for x in power(D, 9)):
                check(3, 3, 9, D, counts)
    rng = Random(340)
    for p, q, r in [(3,3,27), (3,3,81), (2,4,64), (5,5,125), (3,9,81)]:
        for _ in range(700):
            f = rng.randint(2, (r-2)//(q-1))
            D = [None if rng.randrange(12) == 0 else
                 (rng.randrange(f), rng.choice([0,q-1,q,q,q+1,2*q,q*r-1]))
                 for _ in range(f)]
            if all(x is None or x[1] >= q*r for x in power(D, r)):
                check(p, q, r, D, counts)
    for p, q, r, a, b, m, W in [(3,3,243,9,2,53,7), (3,3,729,5,1,145,3),
                                (2,4,512,19,2,53,15), (5,5,625,12,1,51,12)]:
        for L in sorted({b, W}):
            D = shift(q,r,a,b,m,W,L)
            g = m-W+L
            need(check(p,q,r,D,counts) == (g,g,g), 'shift signature')
            # Attach another cyclic component, critical loop and zero column;
            # duplicate incoming columns and extend by randomly rooted trees.
            k = len(D)
            B = D+[(j+k,e) for j,e in D]+[(2*k,q), None, D[0], D[0]]
            for _ in range(40):
                F = B[:]
                for _ in range(rng.randrange(2, 17)):
                    F.append((rng.randrange(len(F)), rng.choice([0,1,q,q+1,q*r-1])))
                if (q-1)*len(F) < r-1 and all(x is None or x[1] >= q*r for x in power(F,r)):
                    check(p,q,r,F,counts)
    for key in ('positive','pure','mixed','critical','zero','ties','multi','lower','upper','largeK'):
        need(counts[key] > 0, 'missing coverage: '+key)
    print('PASS: functional matrices; FS dimensions, arrows, cycle and Farey budgets')
    print(' '.join(f'{key}={counts[key]}' for key in sorted(counts)))


if __name__ == '__main__':
    try:
        main()
    except ValueError as exc:
        print('FAIL:', exc, file=sys.stderr)
        sys.exit(1)
