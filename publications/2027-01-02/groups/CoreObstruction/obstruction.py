#!/usr/bin/env python3
"""Finite obstruction checks, not a proof for general matrices.

Exact F2[t] arithmetic (bit i is the coefficient of t^i). Recover Smith
threshold counts from ranks at consecutive truncations, not from the
product bound. For the Farey tests scan all denominators independently
of mediant refinement. All budgets are checked with integer arithmetic.
"""
import argparse
import sys
from fractions import Fraction
from itertools import permutations, product
from math import gcd, lcm


def require(ok, message):
    if not ok:
        raise ValueError(message)


def mul(x, y):
    z = 0
    while x:
        bit = x & -x
        z ^= y << (bit.bit_length() - 1)
        x ^= bit
    return z


def compose(X, Y):
    def dot(row, col):
        z = 0
        for x, y in zip(row, col):
            z ^= mul(x, y)
        return z
    cols = tuple(zip(*Y))
    return [[dot(row, col) for col in cols] for row in X]


def power(X, n):
    if n == 1:
        return X
    Y = power(X, n // 2)
    Z = compose(Y, Y)
    return compose(Z, X) if n % 2 else Z


def divisible(X, n):
    mask = (1 << n) - 1
    return all(not (x & mask) for row in X for x in row)


def rank(X, n):
    """Binary rank modulo t^n. Pack each output coordinate in n bits."""
    pivots = {}
    mask = (1 << n) - 1
    for col in zip(*X):
        for k in range(n):
            v = sum(((x << k) & mask) << (n*i) for i, x in enumerate(col))
            if not v:
                break
            while v:
                i = v.bit_length()
                if i not in pivots:
                    pivots[i] = v
                    break
                v ^= pivots[i]
    return len(pivots)


def count(X, n):
    # A finite exponent e contributes max(n-e,0) to rank(X,n).
    return rank(X, n+1) - rank(X, n)


def certify_mixed(X, q, s):
    # det order mq+1 < s is basis invariant mod t^s. A functional basis
    # would thus be a permutation with weights. Contractivity forces each
    # cycle of length l to have total weight > q*l (take determinants
    # on that cycle after lifting the weighted permutation). Thus one
    # cycle only, impossible with nonzero trace and dimension > 1.
    m = len(X)
    det = trace = 0
    for i in range(m):
        trace ^= X[i][i]
    for perm in permutations(range(m)):
        term = 1
        for i, j in enumerate(perm):
            term = mul(term, X[i][j])
        det ^= term
    require(m > 1 and q*m+1 < s and det & -det == 1 << (q*m+1),
            'unexpected determinant order')
    require(trace & ((1 << s)-1), 'trace vanished')


def matrix_test(X, q, r, singular=False, corrupt=False):
    m, T, s = len(X), r-1, q*r
    tau = T-(q-1)*m
    require(tau > 0 and divisible(power(X, m), q*m+1), 'contraction failed')
    require(divisible(power(X, r), s), 'r-power failed')
    if singular:
        require(all(not row[-1] for row in X), 'expected zero column')
    else:
        certify_mixed(X, q, s)
    Y = power(X, T)
    h = m-count(Y, s-1)
    require(1 <= h <= m, 'bad Smith deficit')
    Z = Y
    steps = 0
    for j in range(1, (m-1)//h+1):
        if j > 1:
            Z = compose(Z, Y)
        # Negative control substitutes a zero map for the second power.
        if corrupt and j == 2:
            Z = [[0]*m for _ in range(m)]
        u, v = divmod(j*T, m)
        require(count(Z, j*(s-1)) >= m-j*h, 'Smith product bound failed')
        require(divisible(Z, u*(q*m+1)), 'power divisibility failed')
        require(u-q*v <= (q-1)*j and j*tau <= (q*m+1)*v, 'rotation failed')
        steps += 1
    return h, steps


def example(q, weights, mask, singular=False):
    # Weighted cycle plus a trace term and variable higher-order arrows.
    n = len(weights)
    m = 2*n if singular else n
    X = [[0]*m for _ in range(m)]
    for i, w in enumerate(weights):
        X[(i+1) % n][i] = 1 << (q+w)
        if mask >> i & 1:
            X[(i+2) % n][i] ^= 1 << (q+5+i)
    X[0][0] ^= 1 << (q+9)
    if singular:
        X[-1][0] = 1 << (q+5)
    return X


def matrices():
    total = singular = live = steps = longest = 0
    for q, r, weights, zero in [
            (4, 16, (1, 1, 1, -2), False),
            (4, 16, (2, 1, -1, -1), False),
            (4, 16, (0, 0, 1), False),
            (8, 32, (1, 1, 1, -2), False),
            (8, 32, (3, -2), False),
            (4, 16, (5, -4), True)]:
        for mask in range(1 << len(weights)):
            X = example(q, weights, mask, zero)
            h, k = matrix_test(X, q, r, zero)
            total += 1
            singular += zero
            live += h < len(X)
            longest = max(longest, k)
            steps += k
    require(0 < live < total and longest >= 3, 'matrix coverage')
    print(f'PASS: {total-singular} nonfunctional and {singular} singular matrices; '
          f'{live} live; {steps} Smith product checks; max j={longest}')


def bracket(T, m, q, h):
    K, tau = (m-1)//h, T-(q-1)*m
    a, b, c, d = 0, 1, T+1, 1
    for j in range(1, K+1):
        u, v = divmod(j*T, m)
        require(v > 0 and j*tau <= (q*m+1)*v, 'forbidden contact')
        if u*b > a*j:
            a, b = u, j
        if (u+1)*d < c*j:
            c, d = u+1, j
    x, y = b*T-a*m, c*m-d*T
    require(min(x, y) > 0 and b*c-a*d == 1 and b+d > K, 'not adjacent')
    require(d*x+b*y == m and b*d*tau <= (q*m+1)*m, 'product estimate')
    A, B = (a, b) if b <= d else (c, d)
    require(A > 0 and gcd(A, B) == 1 and abs(A*m-B*T) <= 2*h, 'endpoint')
    require(B*tau <= 2*h*(q*m+1) and A*tau <= 2*h*(q+2)*T, 'budget')
    return A, B, b > d


def aggregate(T, q, rows):
    # A_i are the denominators AFTER inversion. Include fully lost rows.
    total = Fraction()
    mass = H = budget = 0
    common, gap = 1, T
    for m, h, A, B in rows:
        mass += m
        H += h
        gap = min(gap, T-(q-1)*m)
        if h < m:
            total += Fraction(B, A)
            common = lcm(common, A)
            budget += A
    P, Q = total.numerator, total.denominator
    require(gcd(P, Q) == 1 and common % Q == 0, 'reduced denominator')
    require(sum(B*(common//A) for m, h, A, B in rows if h < m)*Q == P*common,
            'common denominator identity')
    require(gap > 0 and budget*gap <= 2*(q+2)*T*H, 'aggregate budget')
    require(abs(mass*Q-T*P) <= 2*H*Q, 'aggregate error')
    return Q < common


def arithmetic():
    cases = rejected = right = batches = cancelled = longest = 0
    for q, T in product((3, 4, 5, 8, 9, 16, 25, 27),
                        (*range(3, 100), 124, 127, 242, 255, 624, 728, 1023, 4095, 65535)):
        rows = []
        for m in range(1, min(200, (T-1)//(q-1))+1):
            # The first failing j bounds K exactly. Failure occurs at
            # the latest when j=m, since tau is strictly positive.
            for j in range(1, m+1):
                u, v = divmod(j*T, m)
                if u-q*v > (q-1)*j:
                    break
            lower = (m+j-1)//j
            rejected += lower-1
            rows.append((m, m, 0, 0))
            for h in range(lower, m):
                A, B, high = bracket(T, m, q, h)
                right += high
                longest = max(longest, (m-1)//h)
                cases += 1
                if h == lower:
                    rows.append((m, h, A, B))
        for i in range(0, len(rows), 11):
            cancelled += aggregate(T, q, rows[i:i+11])
            batches += 1
    require(0 < right < cases and cancelled > 0 and longest >= 20, 'Farey coverage')
    print(f'PASS: {cases} Farey brackets ({right} right endpoints); '
          f'{rejected} excluded deficits; max K={longest}')
    print(f'PASS: {batches} rational sums; {cancelled} strict denominator reductions')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        matrix_test(example(4, (1, 1, 1, -2), 15), 4, 16, corrupt=True)
        raise RuntimeError('negative control unexpectedly passed')
    matrices()
    arithmetic()


if __name__ == '__main__':
    try:
        main()
    except ValueError as exc:
        print('FAIL:', exc, file=sys.stderr)
        sys.exit(1)
