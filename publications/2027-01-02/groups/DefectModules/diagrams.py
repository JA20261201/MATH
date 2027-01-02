#!/usr/bin/env python3
"""Complete small F_2 diagrams, independently of the grid constructions.

Maps use bit columns over the binary field; length 99 means infinity.
All parity strings start at level zero. Matrices for b use the ambient
odd indexing but have zeros at all rows lost at level one.
"""
from itertools import combinations_with_replacement, product
import sys

INF = 99


def need(ok, message):
    if not ok:
        raise ValueError(message)


def image(F, x):
    y = 0
    while x:
        bit = x & -x
        y ^= F[bit.bit_length()-1]
        x ^= bit
    return y


def span(cols):
    out = {0}
    for v in cols:
        out |= {a ^ v for a in out}
    return out


def mask(lengths, predicate):
    return sum(1 << i for i, h in enumerate(lengths) if predicate(h))


def maps(left, right, step):
    # A map commuting with the quotient shifts must respect death times.
    pools = []
    for h in left:
        flags = mask(right, lambda l: step < l <= h + step)
        pools.append([v for v in range(1 << len(right)) if (v & flags) == v])
    return product(*pools)


def change(lengths):
    for f in maps(lengths, lengths, 0):
        inv = {image(f, i): i for i in range(1 << len(lengths))}
        if len(inv) == 1 << len(lengths):
            yield f, tuple(inv[1 << i] for i in range(len(lengths)))


def compatible(O, E, A, B):
    live = mask(E, lambda l: l > 1)
    return (not any(image(B, v) for v in A)
            and not any(image(A, v) & live for v in B))


def extendible(O, A, B):
    live = mask(O, lambda l: l > 1)
    hits = {x & live for x in range(1 << len(O)) if not image(A, x)}
    return all(b in hits for b in B)


def separated(A, B):
    # Exactly the canonical coordinates: at most one arrow per vertex.
    for outgoing, incoming in [(A, B), (B, A)]:
        used = 0
        for v in incoming:
            if v & (v-1) or v & used:
                return False
            used |= v
        if any(used & (1 << i) for i, v in enumerate(outgoing) if v):
            return False
    return True


def table(left, right, f):
    return tuple(len(span([v for v, h in zip(f, left) if h <= i])
                     & span([1 << j for j, h in enumerate(right) if h <= k]))
                 for i, k in product((1, 2, 3, INF), repeat=2))


def orbit(O, E, A, B, changes):
    live = mask(O, lambda l: l > 1)
    for (p, pi), (q, qi) in product(changes[O], changes[E]):
        yield (tuple(image(q, image(A, x)) for x in pi),
               tuple(image(p, image(B, x)) & live for x in qi))


def main():
    if sys.argv[1:] == ['--negative-control']:
        O, E, A, B = (2,), (1, 1), (1,), (0, 1)
        need(compatible(O, E, A, B), 'fixture is not square-zero')
        need(extendible(O, A, B), 'square zero alone misses the endpoint')
        return 2
    need(not sys.argv[1:], 'unexpected arguments')
    types = [v for n in range(3)
             for v in combinations_with_replacement((1, 2, 3, INF), n)]
    changes = {x: list(change(x)) for x in types}
    good = bad = classes = 0
    for O, E in product(types, repeat=2):
        allowed, witnesses = set(), set()
        distinct = {}
        for A, B in product(maps(O, E, 0), maps(E, O, 1)):
            if not compatible(O, E, A, B):
                continue
            if extendible(O, A, B):
                good += 1
                allowed.add((A, B))
            else:
                bad += 1
            if not separated(A, B):
                continue
            group = set(orbit(O, E, A, B, changes))
            signature = (table(O, E, A), table(E, O, B))
            need(distinct.setdefault(signature, group) == group,
                 'tables confuse two orbits')
            witnesses.update(group)
        need(allowed == witnesses, 'endpoint vs matched-pair orbit mismatch')
        need(sum(map(len, distinct.values())) == len(allowed),
             'signature not constant on orbits')
        classes += len(distinct)
    need(bad > 0, 'no forbidden diagrams tested')
    print(f'F2: {len(types)**2} length pairs, {good} extendible, '
          f'{bad} obstructed, {classes} matched orbits')
    print('PASS: endpoint vs exhaustive changes of adapted bases')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except ValueError as err:
        sys.exit('FAIL: ' + str(err))
