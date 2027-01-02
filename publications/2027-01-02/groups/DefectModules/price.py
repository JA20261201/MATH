#!/usr/bin/env python3
"""Finite sharp-cost construction checks; Python 3.8+, standard library.

Uses the companion check.py (signed total cochains and cup quotients).
Tests equality for the displayed finite backward/isolated-even modules;
does not prove the general lower bound. --negative-control has status 1.
"""
import argparse
from pathlib import Path
import random
import runpy
import sys

from_check = runpy.run_path(str(Path(__file__).with_name('check.py')))
Module, unit, grid, test, power, basis, check, direct_sum = (
    from_check[name] for name in
    ('Module', 'unit', 'grid', 'test', 'power', 'basis', 'check', 'direct_sum')
)


def short_last(r, s, ell, h):
    if ell == h+1:
        return grid(r, s, ell, h)
    M = Module()
    u = M.node()
    for j in range(1, h+1):
        D = {(a, b): M.node() for a in range(r) for b in range(s)
             if not (a == r-1 and b) and not (j > ell and a and b == s-1)}
        for (a, b), v in D.items():
            if (a+1, b) in D:
                M.N[v] = unit(D[a+1, b])
            if (a, b+1) in D:
                M.T[v] = unit(D[a, b+1])
        M.T[u] = unit(D[r-1, 0])
        u = M.node()
        M.N[u] = unit(D[0, s-1])
    last = M.string(M.N, r)
    M.T[u] = unit(last[-1])
    return M.matrices()


def verify(p, r, s, N, T, blocks, negative=False):
    f = len(basis(p, power(p, T, s-1)))
    expected = sum(max(h, ell)+(r-2)*ell for _, ell, h in blocks)
    if negative:
        expected -= 1
    check(f == expected, 'full-block cost %d, expected %d' % (f, expected))
    return test(p, r, s, N, T, blocks, max(max(ell, h) for _, ell, h in blocks)+2)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    rng = random.Random(3301)
    singles = sums = ranks = 0
    for p, r, s in [(2, 4, 4), (3, 3, 3), (3, 9, 3), (5, 5, 5)]:
        blocks = [('b' if ell else 'E', ell, h)
                  for h in range(1, 5) for ell in [0]+list(range(2, h+2))]
        parts = [short_last(r, s, ell, h) for _, ell, h in blocks]
        for part, block in zip(parts, blocks):
            ranks += verify(p, r, s, *part, [block], args.negative_control)
            singles += 1
        for indices in [[0, 1, 1, 4, 5, 8, 13], [2, 3, 6, 7, 9, 10, 11, 12]]:
            N, T = direct_sum(p, [parts[i] for i in indices], rng)
            ranks += verify(p, r, s, N, T, [blocks[i] for i in indices])
            sums += 1
        print('PASS p=%d r=%d s=%d: %d finite single, 2 mixed' % (p,r,s,len(parts)))
    print('PASS sharp finite construction: %d single, %d mixed; %d flag ranks' %
          (singles, sums, ranks))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
