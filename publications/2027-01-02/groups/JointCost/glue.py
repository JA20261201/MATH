#!/usr/bin/env python3
"""Direct admissibility search and realization at the predicted minimum.

Run alongside the reviewed check.py. No Toeplitz parametrization or packet
algorithm is used in the search. A profile is (finite lengths, persistent count).
"""
import itertools
from pathlib import Path
import runpy
import sys


core = runpy.run_path(str(Path(__file__).with_name("check.py")))
basis, unit, verify = (core[k] for k in ("basis", "unit", "verify"))


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def parts(n, cap):
    if not n:
        yield ()
    for i in range(1, min(n, cap)+1):
        for tail in parts(n-i, i):
            yield (i,)+tail


def profiles(n):
    for d in range(n+1):
        for lengths in parts(n-d, n):
            yield lengths, d


def size(data):
    lengths, d = data
    return sum(lengths)+d


def values(data):
    lengths, d = data
    return [d+sum(h > i for h in lengths) for i in range(max(lengths, default=0)+1)]


def edges(data):
    lengths, d = data
    a = 0
    for h in lengths:
        yield None, a
        for j in range(a, a+h-1):
            yield j, j+1
        yield a+h-1, None
        a += h
    for i in range(d):
        yield None, a+i


def respects(pair, target):
    x, y = pair
    lengths, d = target
    start = 0
    for h in lengths:
        if x[start:start+h-1] != y[start+1:start+h]:
            return False
        start += h
    return not any(x[start:])


def brute(p, source, target):
    n, m = size(source), size(target)
    vectors = list(itertools.product(range(p), repeat=m))
    zero = vectors[0]
    allowed = {(u, v) for u in vectors for v in vectors if respects((u, v), target)}
    pairs = [(n if i is None else i, n if j is None else j) for i, j in edges(source)]
    best, matrix, valid = -1, None, 0
    for trial in itertools.product(vectors, repeat=n):
        cols = trial+(zero,)
        if not all((cols[i], cols[j]) in allowed for i, j in pairs):
            continue
        valid += 1
        F = tuple({i: x for i, x in enumerate(v) if x} for v in trial)
        rank = len(basis(p, F))
        if rank > best:
            best, matrix = rank, F
    return best, matrix, valid


def bound(source, target, bad):
    left, a = source
    right, b = target

    def cut(d):
        return min(sum(h-d for h in right if h < t)+sum(l-d for l in left if l >= t)
                   for t in range(1, max(left+right, default=0)+2))
    return min(cut(0)+a, size(target) if bad else cut(1)+len(right)+b)


def push(data, cols, f):
    out = []
    for i, j in edges(data):
        v = cols[i].copy() if i is not None else {}
        if j is not None:
            v.update({a+f: b for a, b in cols[j].items()})
        out.append(v)
    return tuple(out)


def test(p, source, target, bad=False):
    n, m = size(source), size(target)
    rnk, F, valid = brute(p, source, target)
    pred = bound(source, target, bad)
    need(rnk == pred, f"admissible rank {rnk}, cut prediction {pred}")
    f = n+m-rnk
    independent, inj = (), []
    # Attach a distinct extra coordinate to each dependent column.
    for x in F:
        v = x.copy()
        if len(basis(p, independent+(x,))) == len(independent):
            v[m+len(inj)-len(independent)] = 1
        else:
            independent += (x,)
        inj.append(v)
    need(len(basis(p, inj)) == n, "odd embedding failed")
    R = push(source, inj, f)
    C = tuple(unit(i) for i in range(m, f))
    S = push(target, [unit(i) for i in range(m)], f)+C+tuple(unit(i+f) for i in range(m, f))
    inp = f, R, S, (), (), C, (values(source), values(target))
    order = 4 if p == 2 else p
    rounds = verify(p, order, order, inp)
    return p**(n*m), valid, rounds


def main():
    pair = (((2,), 2), ((2, 2), 0))
    if sys.argv[1:] == ["--negative-control"]:
        test(2, *pair, bad=True)
        return 2
    need(not sys.argv[1:], "usage: python3 glue.py [--negative-control]")
    for p, limit in [(2, 3), (3, 2), (5, 2)]:
        items = [a for n in range(limit+1) for a in profiles(n)]
        cases = list(itertools.product(items, repeat=2))
        if p == 2:
            cases += [pair, (((3,), 1), ((2,), 2)), (((2, 2), 0), ((3, 1), 0))]
        trials = valid = rounds = 0
        for a, b in cases:
            t, v, j = test(p, a, b)
            trials += t
            valid += v
            rounds += j
        print(f"p={p}: {len(cases)} pairs; {trials} maps; {valid} admissible; "
              f"{rounds} tensor checks per parity")
    print("PASS: two cuts, exhaustive admissibility, minimal gluing and realization")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as err:
        sys.exit("FAIL: " + str(err))
