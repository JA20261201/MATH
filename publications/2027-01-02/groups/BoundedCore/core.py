#!/usr/bin/env python3
"""Finite F2 checks of the invariant core, not a proof in general.

Parity 0,1 denotes odd,even, hence B,A with D,G in the alternating
case and A,B with R,S in the marked case. Each vector is a bit mask;
the two maps of F are coordinate projections onto disjoint supports.
We compare quotient maps induced by inclusion, not just dimensions.
"""
import argparse
from random import Random
import sys

ZERO = frozenset([0])


def check(test, msg):
    if not test:
        raise ValueError(msg)


def add(a, b):
    return frozenset(x ^ y for x in a for y in b)


def span(xs):
    v = ZERO
    for x in xs:
        if x not in v:
            v = v | {x ^ y for y in v}
    return v


def basis(xs):
    v = ZERO
    for x in sorted(xs):
        if x not in v:
            yield x
            v = v | {x ^ y for y in v}


def relation(edges):
    # Pack pairs only for binary addition.
    edges = list(edges)
    n = max([1] + [x.bit_length() for x, y in edges])
    return frozenset((z % (1 << n), z >> n)
                     for z in span(x | (y << n) for x, y in edges))


def pre(r, v):
    return frozenset(x for x, y in r if y in v)


class Diagram:
    def __init__(self, alt, masks, edges, marks=(ZERO, ZERO), c=ZERO):
        self.alt, self.f, self.r, self.w = alt, masks, edges, marks
        self.step = 1 if alt else 0
        self.z = [(ZERO, c)]
        check(not (masks[0] & masks[1]), 'nonzero composite')
        check(c <= pre(edges[1], ZERO), 'bad endpoint')
        self.head = []
        for i in range(2):
            j = i ^ self.step
            incoming = frozenset(y for x, y in edges[j] if not x)
            self.head.append(incoming & {x for x, y in edges[i]} if alt else incoming)
            check(marks[i] <= incoming and self.image(i, marks[i]) <= marks[1-i],
                  'bad marks')
            check(all((x & masks[i], y & masks[j]) in edges[1-i]
                      for x, y in edges[i]), 'transport')
        # Stop only when BOTH full backwards spaces have stabilized.
        while True:
            prev = self.z[-1]
            nxt = tuple(pre(edges[i], prev[i ^ self.step]) for i in range(2))
            check(all(prev[i] <= nxt[i] for i in range(2)), 'nonmonotone')
            if nxt == prev:
                break
            self.z.append(nxt)

    def image(self, i, v):
        return {x & self.f[i] for x in v}

    def reach(self, i, n):
        return self.z[min(n, len(self.z)-1)][i]

    def length(self, i, t):
        return 2*t+1+i if self.alt else t

    def loss(self, i, t):
        return add(self.w[i], self.head[i] & self.reach(i, self.length(i, t)))

    def restrict(self, v):
        for i in range(2):
            check(self.image(i, v[i]) <= v[1-i], 'unstable core')
        edges = [frozenset((x, y) for x, y in self.r[i]
                           if x in v[i] and y in v[i ^ self.step]) for i in range(2)]
        return Diagram(self.alt, self.f, edges, [v[i] & self.w[i] for i in range(2)],
                       v[1] & self.z[0][1])

    def seed(self):
        keep = [set(), set()]
        cost = 0
        for i in range(2):
            used = self.loss(i, 0)
            # Adapt a basis to the two loss flags. At finite death t choose
            # representatives reaching the endpoint without adding a mark.
            for t in range(1, len(self.z)+1):
                n = self.length(i, t)
                for x in sorted(self.head[i] & self.reach(i, n)):
                    if x in used:
                        continue
                    used = used | {x ^ y for y in used}
                    cost += 2*t+1+i
                    j = i
                    keep[j].add(x)
                    for left in reversed(range(n)):
                        k = j ^ self.step
                        x = min(y for a, y in self.r[j]
                                if a == x and y in self.reach(k, left))
                        keep[k].add(x)
                        j = k
                check(used == self.loss(i, t), 'incomplete finite flag')
            for x in sorted(self.head[i]):
                if x not in used:
                    used = used | {x ^ y for y in used}
                    cost += 2
                    keep[i].add(x)
                    if self.alt:
                        keep[1-i].add(min(y for a, y in self.r[i] if a == x))
        v = [span(keep[i] | self.image(1-i, keep[1-i])) for i in range(2)]
        check(size(v) <= 2*cost, 'seed bound')
        return v, cost

    def repair(self, v):
        a, b = v
        if self.alt:
            # Here b is the EVEN space A. Include the first successor.
            terminal = self.reach(0, 1)
            extra = [min(y for x, y in self.r[1] if x == z and y in terminal)
                     for z in basis(b & self.reach(1, 2))]
            a = add(a, span(extra))
            b = add(b, span(self.image(0, extra)))
        else:
            c = self.z[0][1]
            extra = [min(y for y in self.w[1] if (y ^ z) in c)
                     for z in basis(b & add(self.w[1], c))]
            b = add(b, span(extra))
            a = add(a, span(self.image(1, extra)))
        return a, b


def size(v):
    return sum(len(s).bit_length()-1 for s in v)


def compare(big, small):
    # Same vector represents each class under inclusion and u. With F
    # restricted as well, commutation follows on representatives.
    for i in range(2):
        h = small.head[i]
        check(h <= big.head[i], 'head inclusion')
        for t in range(max(len(big.z), len(small.z))+1):
            d = big.loss(i, t)
            check(small.loss(i, t) == h & d, f'injectivity parity={i} stage={t}')
            check(add(h, d) == big.head[i], 'surjectivity')
            for m in (big, small):
                e = m.loss(i, t)
                check(e <= m.loss(i, t+1), 'u')
                check(m.image(i, m.head[i]) <= m.head[1-i] and
                      m.image(i, e) <= m.loss(1-i, t+i), 'alpha')


def test(m, challenge=False, negative=False):
    v, cost = m.seed()
    if challenge:
        # The deliberately broken variant discards the entire repair.
        uncorrected = m.restrict(v)
        check(uncorrected.loss(1, 0) < (uncorrected.head[1] & m.loss(1, 0)),
              'challenge missed extra stage-zero loss')
        if negative:
            compare(m, uncorrected)
            raise ValueError('undetected broken variant')
    v = m.repair(v)
    check(size(v) <= 4*cost, 'core bound')
    sub = m.restrict(v)
    if m.alt:
        check(sub.reach(1, 2) == v[1] & m.reach(1, 2), 'two-step repair')
    else:
        check(add(sub.w[1], sub.z[0][1]) == v[1] & add(m.w[1], m.z[0][1]),
              'decomposition repair')
    compare(m, sub)


def sample(rng, alt):
    n = rng.randrange(1, 6)
    p = rng.randrange(n+1)
    masks = ((1 << p)-1, ((1 << rng.randrange(n-p+1))-1) << p)
    r = [set(), set()]
    for i in range(2):
        for _ in range(rng.randrange(n+2)):
            x = rng.randrange(1 << n) if rng.randrange(3) else 0
            y = rng.randrange(1 << n) if rng.randrange(3) else 0
            r[i].add((x, y))
            r[1-i].add((x & masks[i], y & masks[i ^ int(alt)]))
    edges = list(map(relation, r))
    if alt:
        return Diagram(alt, masks, edges)
    marks = [set(), set()]
    for i in range(2):
        for x, y in sorted(edges[i]):
            if not x and rng.randrange(4) == 0:
                marks[i].add(y)
                marks[1-i].add(y & masks[i])
    c = span(x for x in sorted(pre(edges[1], ZERO)) if rng.randrange(4) == 0)
    return Diagram(alt, masks, edges, list(map(span, marks)), c)


def chains(alt):
    # Two parallel copies with an F-arrow between them. Both parities
    # start chains, with finite deaths later than the first stage.
    n = 12 if alt else 6
    half = n // 2
    masks = ((1 << half)-1, ((1 << half)-1) << half)
    edges = [set(), set()]
    for i in range(2):
        bit = i * 3 + i * half
        j = i
        edges[j ^ int(alt)].add((0, 1 << bit))
        length = 6 if alt else 3
        for k in range(length):
            index = k//2 if alt else k
            x = 1 << (j*half + i*3 + index)
            y = 1 << ((j ^ int(alt))*half + i*3 + ((k+1)//2 if alt else k+1)) if k+1 < length else 0
            edges[j].add((x, y))
            j ^= int(alt)
    # Copy each edge under transport, giving nonzero arrows in both directions.
    for i, r in enumerate(list(map(set, edges))):
        for x, y in r:
            edges[1-i].add((x & masks[i], y & masks[i ^ int(alt)]))
    return Diagram(alt, masks, list(map(relation, edges)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    # Odd 1 -> even 2, generating even 1 and odd 2 under F.
    # Even 1 needs omitted odd 4 to reach zero in two steps.
    alt = Diagram(True, (1, 2), [relation([(1, 2), (0, 1), (4, 0)]),
                                 relation([(0, 1), (1, 2), (1, 4)])])
    test(alt, True, args.negative_control)
    # Even 1 = 2 + 3 needs both W' and C; neither summand is in the seed.
    marked = Diagram(False, (1, 0), [relation([(0, 1)]),
                                     relation([(0, 1), (0, 2), (3, 0)])],
                     (ZERO, span([2])), span([3]))
    test(marked, True)
    rng = Random(333)
    for regime in (True, False):
        test(chains(regime))
        for _ in range(1000):
            test(sample(rng, regime))
    print('PASS: 1000 alternating + 1000 marked samples; two chain diagrams and both repair challenges; '
          'inclusion, u, alpha through stabilization and dimension bounds')


if __name__ == '__main__':
    try:
        main()
    except ValueError as err:
        sys.exit('FAIL: ' + str(err))
