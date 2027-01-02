#!/usr/bin/env python3
"""Finite controls for the zero-backward-arrow rank calculation.

Directly enumerate every matrix with the prescribed head columns and
test membership of generator images in the target relation's span.
Compare the *entire* set with the rectangular-window parameterization.
For zero head maps also compare the maximum rank with the first cut
after shortening the finite source strings. No cohomology is computed.
"""
import argparse
from itertools import combinations_with_replacement, product
from math import inf
import sys


def layout(lengths):
    pos = 0
    heads, edges = [], []
    for length in lengths:
        heads.append(pos)
        edges.append((None, pos))
        if length == inf:  # persistent: one coordinate, no outgoing edge
            pos += 1
        else:
            edges.extend((j, j+1) for j in range(pos, pos+length-1))
            pos += length
            edges.append((pos-1, None))
    return pos, heads, edges


def target_span(p, n, edges):
    zero = (0,)*n
    basis = {j: zero[:j]+(1,)+zero[j+1:] for j in range(n)}
    basis[None] = zero
    span = {zero+zero}
    for i, j in edges:
        edge = basis[i]+basis[j]
        span = {tuple((a+c*b) % p for a, b in zip(v, edge))
                for v in span for c in range(p)}
    return span


def rank(p, columns):
    pivots = {}
    for col in columns:
        for j in range(len(col)):
            a = col[j]
            if a and j not in pivots:
                pivots[j] = tuple(y*pow(a, -1, p) % p for y in col)
                break
            if a:
                col = tuple((b-a*c) % p for b, c in zip(col, pivots[j]))
    return len(pivots)


def pairings(src, tgt, chosen=()):
    i = len(chosen)
    if i == len(src):
        yield chosen
    else:
        yield from pairings(src, tgt, chosen+(None,))
        for j, h in enumerate(tgt):
            if h <= src[i] and j not in chosen:
                yield from pairings(src, tgt, chosen+(j,))


def direct(p, source, target, span, pairs):
    m, sh, edges = source
    n, th, _ = target
    zero = (0,)*n
    cols = {None: zero}
    for head, partner in zip(sh, pairs):
        cols[head] = (zero if partner is None else
                      tuple(int(j == th[partner]) for j in range(n)))
    free = [j for j in range(m) if j not in cols]
    valid = set()
    for values in product(range(p), repeat=n*len(free)):
        for t, j in enumerate(free):
            cols[j] = values[n*t:n*(t+1)]
        if all(cols[i]+cols[j] in span for i, j in edges):
            valid.add(tuple(cols[j] for j in range(m)))
    return valid, p**(n*len(free))


def windows(p, src, tgt, pairs):
    m, sh, _ = layout(src)
    n, th, _ = layout(tgt)
    cols = [[0]*n for _ in range(m)]
    diagonals = []
    for i, ell in enumerate(src):
        for j, h in enumerate(tgt):
            if ell == inf:
                cols[sh[i]][th[j]] = int(j == pairs[i])
            elif h <= ell:
                for t in range(h):
                    cols[sh[i]+t][th[j]+t] = int(j == pairs[i])
                for d in range(1, ell-h+1):
                    diagonals.append([(sh[i]+d+t, th[j]+t) for t in range(h)])
    valid = set()
    for values in product(range(p), repeat=len(diagonals)):
        for diagonal, value in zip(diagonals, values):
            for i, j in diagonal:
                cols[i][j] = value
        valid.add(tuple(map(tuple, cols)))
    return valid


def cut(src, tgt, wrong):
    lengths = [ell-(0 if wrong else 1) for ell in src if ell != inf]
    return min(sum(h for h in tgt if h < t) + sum(x for x in lengths if x >= t)
               for t in range(1, max(lengths, default=0)+2))


def cases():
    yield (2,), (2,)
    small = [a for d in range(4)
             for a in combinations_with_replacement((1, 2, 3, inf), d)
             if layout(a)[0] <= 3]
    for src, tgt in product(small, repeat=2):
        if (src, tgt) != ((2,), (2,)):
            yield src, tgt
    yield (2, 2), (1, 2)
    yield (3, 1), (2, 1, inf)
    yield (2, inf, 2), (2, 2)
    yield (4,), (2, 1)
    yield (3, 2), (2, 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    for p in (2, 3):
        cache = {}
        zero = paired = tested = legal = 0
        for src, tgt in cases():
            source = layout(src)
            target = layout(tgt)
            if tgt not in cache:
                cache[tgt] = target_span(p, target[0], target[2])
            for pairs in pairings(src, tgt):
                valid, total = direct(p, source, target, cache[tgt], pairs)
                if not valid or valid != windows(p, src, tgt, pairs):
                    sys.exit('FAIL: window set mismatch %s' % ((p, src, tgt, pairs),))
                best = max(rank(p, cols) for cols in valid)
                if all(j is None for j in pairs):
                    if best != cut(src, tgt, args.negative_control):
                        sys.exit('FAIL: zero-head maximum rank disagrees with source cut')
                    zero += 1
                else:
                    paired += 1
                tested += total
                legal += len(valid)
        print('PASS p=%d: %d zero heads, %d paired; %d candidates, %d morphisms'
              % (p, zero, paired, tested, legal))


if __name__ == '__main__':
    main()
