#!/usr/bin/env python3
"""Finite F_2 checks only, not a proof. CPython 3.10+, standard library.
Run: python3 -I -B check.py   (also with -O); --negative-fixture must fail.
A polynomial is a bit vector: bit i denotes the squarefree monomial whose
variables are the set bits of i. All ranks are over F_2.
"""
from math import comb
import sys


class Failure(Exception):
    pass


def check(ok, context):
    if not ok:
        raise Failure(str(context))


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def mul_monomial(g, i):
    return sum(1 << (j | i) for j in bits(g) if not j & i)


def insert(span, x):
    while x:
        k = x.bit_length()
        if k not in span:
            span[k] = x
            return True
        x ^= span[k]
    return False


def basis(vectors):
    result = {}
    for x in vectors:
        insert(result, x)
    return result


def kernel(columns):
    pivots = {}
    null = []
    for j, x in enumerate(columns):
        y = 1 << j
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x, y
                break
            a, b = pivots[k]
            x ^= a
            y ^= b
        else:
            null.append(y)
    return null


def apply(columns, x):
    out = 0
    for i in bits(x):
        out ^= columns[i]
    return out


def ranks(A, D):
    # Image of A_u at level t is (A_u+D_t)/D_t; u >= t.
    return {(t, u): sum(insert(span, x) for x in A[u])
            for t in range(len(A)) for u in range(t, len(A))
            for span in [D[t].copy()]}


def tower(n, g):
    size = 1 << n
    top = size - 1
    check(g.bit_length() <= size and all(i.bit_count() >= 2 for i in bits(g)),
          ('invalid input', n, g))
    d = [mul_monomial(g, i) for i in range(size)]
    K = kernel(d)
    I = list(basis(d).values())
    check(len(K) + len(I) == size and all(not apply(d, x) for x in K + I),
          ('kernel/image', n, g))
    A, DN, DB = [], [], []
    for t in range(n + 1):
        high = [1 << i for i in range(size) if i.bit_count() >= t + 1]
        low = sum(1 << i for i in range(size) if i.bit_count() < t + 2)
        A.append(kernel(x & low for x in d))
        DN.append(basis(I + high))
        DB.append(basis(K + high))
        check(all(not (apply(d, x) & low) for x in DB[t].values()),
              ('denominator', n, g, t))
    N, B = ranks(A, DN), ranks(A, DB)
    # B_t = N_t / image(N_n); verify also on every restriction.
    for (t, u), rank in B.items():
        check(rank == N[t, u] - N[t, n], ('global quotient', n, g, t, u))
        if u > n - 2:
            check(rank == 0, ('terminal', n, g, t, u))
        else:
            check(rank == B[n-2-u, n-2-t], ('adjoint ranks', n, g, t, u))
    # For each u in the left numerator, reverse the monomial indices
    # of g*u. Dotting this with v extracts the top coefficient of u*g*v.
    # Both denominator checks follow by symmetry as t runs over all levels.
    reverse_d = [sum(1 << (top ^ i) for i in bits(x)) for x in d]
    for t in range(n - 1):
        j = n - 2 - t
        rows = []
        for x in A[t]:
            w = apply(reverse_d, x)
            if w:
                check(all((w & y).bit_count() % 2 == 0 for y in DB[j].values()),
                      ('pairing denominator', n, g, t))
                rows.append(sum(1 << k for k, y in enumerate(A[j])
                                if (w & y).bit_count() % 2))
        check(len(basis(rows)) == B[t, t] == B[j, j], ('pairing rank', n, g, t))
    return N, B


def horizon(B):
    # Map B_{t+h}->B_t is zero for all t iff h exceeds every live gap.
    return max((1 + u - t for (t, u), value in B.items() if value), default=0)


def point_delay(B, a):
    return max((1 + u - t for (t, u), value in B.items()
                if t == a and value), default=0)


def quadratic(r):
    return sum(1 << (3 << (2*i)) for i in range(r))


def shear(g, i, m):
    # Involution x_i -> x_i + x^m, with i absent from m.
    check(not m & (1 << i) and m.bit_count() >= 2, 'invalid shear')
    out = g
    for j in bits(g):
        if j & (1 << i) and not j & m:
            out ^= 1 << ((j ^ (1 << i)) | m)
    return out


def split(c, f, r, residual):
    q = quadratic(r)
    g = q ^ sum(1 << (i << (2*r)) for i in bits(f))
    n = c + 2*r
    actual = tower(n, g)
    p = [len(basis(mul_monomial(q, i) for i in range(1 << (2*r))
                   if i.bit_count() == j)) for j in range(2*r + 1)]
    for kind, (full, small) in enumerate(zip(actual, residual)):
        for (t, u), observed in full.items():
            predicted = 0 if t < r else (1 << r) * small[min(c,t-r), min(c,u-r)]
            if t == u:
                predicted += sum(a*comb(c,t-j) for j,a in enumerate(p) if 0 <= t-j <= c)
            check(observed == predicted, ('split', c, f, r, kind, t, u))
    check(horizon(actual[1]) == max(1, horizon(residual[1])), ('split delay', c, f, r))
    if c >= 2:
        m = 3 << (2*r)
        changed = shear(g, 0, m)
        check(changed != g and shear(changed, 0, m) == g, ('nonlinear', c, f, r))
        check(tower(n, changed) == actual, ('sheared ranks', c, f, r))
        return 1
    return 0


def extreme(c, s):
    f = 1 << ((1 << s) - 1)
    if c >= s + 2:
        f ^= 1 << ((1 << c) - 4)
    return f


def main(negative):
    if negative:
        c, s = 7, 3
        h = horizon(tower(c, extreme(c,s))[1])
        check(h <= c-4, f'negative fixture: c=7 s=3 delay={h} exceeds false bound 3')
        return
    exhaustive = residuals = sharp = splits = shears = 0
    pointwise = rank_tests = extreme_ranks = 0
    # All order >= 2 polynomials, including 0, in exactly four variables.
    masks = [1 << i for i in range(16) if i.bit_count() >= 2]
    for code in range(1 << len(masks)):
        tower(4, apply(masks, code))
        exhaustive += 1
    for c in range(9):
        examples = {0}
        for s in range(3, c+1):
            examples.add(extreme(c,s))
            examples.add(1 << ((1 << s)-1))
            examples.add(sum(1 << i for i in range(1 << c) if i.bit_count() >= s))
        for f in sorted(examples):
            data = tower(c, f)
            residuals += 1
            h = horizon(data[1])
            if f:
                s = min(i.bit_count() for i in bits(f))
                bound = max(s-1,c-3)
                check(h <= bound, ('bound', c, s, f, h))
                pure = f == 1 << ((1 << s) - 1)
                extremal = f == extreme(c,s)
                for a in range(c+1):
                    delay = point_delay(data[1], a)
                    if a == 0:
                        low = upper = s-1
                    elif a >= c-s:
                        low = upper = max(0, c-1-a)
                    else:
                        low, upper = s-1, c-2-a
                    check(low <= delay <= upper,
                          ('pointwise bound', c, s, f, a, low, delay, upper))
                    if pure:
                        check(delay == low, ('pure pointwise', c, s, a, delay))
                    if extremal:
                        check(delay == upper, ('extreme pointwise', c, s, a, delay))
                    pointwise += 1
                rank_f = len(basis(mul_monomial(f, i) for i in range(1 << c)))
                check(rank_f >= 1 << (c-s), ('rank lower', c, s, f, rank_f))
                if pure:
                    check(rank_f == 1 << (c-s), ('pure rank', c, s, rank_f))
                if extremal and c >= s+2:
                    check(rank_f == (1 << (c-s)) + 2, ('extreme rank', c, s, rank_f))
                    extreme_ranks += 1
                rank_tests += 1
                if extremal:
                    check(h == bound, ('sharp', c, s, h))
                    sharp += 1
            else:
                check(h == 0, ('zero', c))
            for r in range(1, 1 + (8-c)//2):
                shears += split(c,f,r,data)
                splits += 1
    print(f'PASS F2 pairing and restriction ranks: n=4 exhaustive={exhaustive}; '
          f'residual={residuals}; split={splits}; nonlinear={shears}')
    print(f'PASS delay: sharp={sharp} (all 3 <= s <= c <= 8); total variables <= 8')
    print(f'PASS pointwise delay: levels={pointwise}; rank lower={rank_tests}; ' 
          f'extreme +2 ranks={extreme_ranks}')


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--negative-fixture']):
        sys.exit('usage: check.py [--negative-fixture]')
    try:
        main(len(sys.argv) == 2)
    except Failure as error:
        sys.exit(str(error))
