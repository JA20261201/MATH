"""Finite binary checks of the two-flag generator formula.

Enumerate submodules of a nilpotent space U by row-reduced bases over F_2.
Each space is a bit mask: bit v records membership of vector v (itself a
binary integer).  Enumerate maps phi on U/B killing t(U/B) up to kernel:
the choice of kernel fixes all image dimensions, including the objective.
No search for the generators used in the manuscript proof is assumed.
"""
from itertools import combinations
import sys


def check(ok, message):
    if not ok:
        raise SystemExit('FAIL: ' + message)


def partitions(n, limit):
    if not n:
        yield ()
    for size in range(min(n, limit), 0, -1):
        for rest in partitions(n - size, size):
            yield (size,) + rest


def dim(space):
    return space.bit_count().bit_length() - 1


def vectors(mask):
    while mask:
        v = mask & -mask
        yield v.bit_length() - 1
        mask ^= v


def all_spaces(n):
    for d in range(n + 1):
        for pivots in combinations(range(n), d):
            # Pivot columns form an identity matrix; entries before each
            # leading one must vanish. The remaining entries are free.
            free = [(i, j) for i, p in enumerate(pivots)
                    for j in range(p+1, n) if j not in pivots]
            for coeff in range(1 << len(free)):
                rows = [1 << p for p in pivots]
                for b in vectors(coeff):
                    i, j = free[b]
                    rows[i] |= 1 << j
                span = [0]
                for row in rows:
                    span += [v ^ row for v in span]
                yield sum(1 << v for v in span)


def powers(shape):
    n = sum(shape)
    # Block coordinates run from bottom to top. Clear the lowest
    # coordinate of every block before shifting down.
    starts = sum(1 << sum(shape[:i]) for i in range(len(shape)))
    table = [tuple(range(1 << n))]
    for _ in range(max(shape, default=0) + 1):
        table.append(tuple((v & ~starts) >> 1 for v in table[-1]))
    return table


def image(space, op):
    result = 0
    for v in vectors(space):
        result |= 1 << op[v]
    return result


def sub(a, b):
    return a & b == a


def rank(space, kernel):
    return dim(space) - dim(space & kernel)


def flag_terms(B, kernel, table, images, tB):
    terms = []
    previous = 0
    for i in range(1, len(table)):
        # For Y = U/B, preimage of Y[t^i] in U is W = {u:t^i u in B}.
        # delta(t^(i-1)Y[t^i]) is (B intersect t^i U) modulo tB,
        # meaning the image of this intersection under B -> B/tB.
        W = sum(1 << v for v, out in enumerate(table[i]) if B >> out & 1)
        b = rank(B & images[i], tB)
        terms.append(previous + b)
        previous = rank(W, kernel)
    # Last power is beyond the nilpotency index, so no later cut matters.
    return terms


def examine(shape, spaces, negative):
    table = powers(shape)
    U = (1 << len(table[0])) - 1
    images = [image(U, op) for op in table]
    stable = {}
    for V in spaces:
        tV = image(V, table[1])
        if sub(tV, V):
            stable[V] = (tV, dim(V)-dim(tV))
    kernels = [K for K in stable if sub(images[1], K)]
    counts = [len(stable), 0, 0, 0, 0]
    for B, (tB, base) in stable.items():
        over = [(V, cost) for V, (_, cost) in stable.items() if sub(B, V)]
        for K in kernels:
            if not sub(B, K):
                continue
            # Minimize over every intermediate submodule, independently
            # of the formula being tested.
            top = rank(U, K)
            prices = [None] * (top + 1)
            for V, cost in over:
                d = rank(V, K)
                if prices[d] is None or prices[d] > cost:
                    prices[d] = cost
            terms = flag_terms(B, K, table, images, tB)
            c = min(terms)
            endpoints = min(terms[0], terms[-1])
            check(terms[-1] == top, 'last cut')
            check(None not in prices, 'missing intermediate value')
            check(prices == [base + max(0, d-c) for d in range(top+1)],
                  'two-flag price formula')
            counts[1] += 1
            counts[2] += len(prices)
            counts[3] += int(c < endpoints)
            counts[4] += int(0 < c < endpoints)
            if negative and 0 < c < endpoints:
                check(prices[top] == base + max(0, top-endpoints),
                      'false claim: the two endpoint cuts suffice')
    return counts


def main():
    check(sys.argv[1:] in ([], ['--negative-control']), 'unexpected argument')
    negative = len(sys.argv) > 1
    totals = [0] * 5
    types = 0
    for n in ([6] if negative else range(7)):
        spaces = list(all_spaces(n))
        # Number of subspaces of a binary n-space (Gaussian binomial sum).
        check(len(set(spaces)) == len(spaces) == [1, 2, 5, 16, 67, 374, 2825][n],
              'subspace inventory')
        for shape in ([(2, 2, 2)] if negative else partitions(n, n)):
            if shape == (1,)*6:
                continue
            counts = examine(shape, spaces, negative)
            totals = [a+b for a, b in zip(totals, counts)]
            types += 1
            if shape == (2, 2, 2):
                check(counts[4] > 0, 'no strict positive internal cut')
    if negative:
        raise SystemExit(2)
    print('PASS binary flags: %d Jordan types, %d submodules, %d (B,kernel) cases, '
          '%d minimum prices' % (types, *totals[:3]))
    print('PASS strict interior bottlenecks: %d cases, %d with positive minimum cut'
          % tuple(totals[3:]))


if __name__ == '__main__':
    main()
