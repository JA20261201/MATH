"""Finite restriction tests for the Klein group over F_2, using only Python 3.

Matrix rows are bit masks, low coordinate first.  A subspace is represented
by its annihilating equations, not by a list of its elements.  Group elements
0,1,2,3 multiply by XOR.  All computations are exact.
"""
import argparse
import sys
from itertools import product

LINES = (1, 2, 3)
BAR_MAX = 5
CHAIN_MAX = 10


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def eliminate(rows, keep):
    """Equations on the first keep coordinates after existential projection.

    Highest pivot first: no linear combination involving a pivot >= keep
    can be supported entirely on the retained coordinates.
    """
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            if p not in pivots:
                pivots[p] = x
                break
            x ^= pivots[p]
    return tuple(x for p, x in pivots.items() if p < keep)


def rank(rows):
    return len(eliminate(rows, max((x.bit_length() for x in rows), default=0)))


def subset(a, b):
    """Solution space of a contained in that of b (independent rows)."""
    return rank(a + b) == len(a)


def identity(n):
    return tuple(1 << i for i in range(n))


def add(a, b):
    return tuple(x ^ y for x, y in zip(a, b, strict=True))


def combine(x, a):
    out = 0
    while x:
        j = x & -x
        out ^= a[j.bit_length() - 1]
        x ^= j
    return out


def mul(a, b):
    return tuple(combine(x, b) for x in a)


def diagonal(blocks):
    out = []
    for a in blocks:
        start = len(out)
        out.extend(x << start for x in a)
    return tuple(out)


def block(kind, size):
    """Return the two generator differences. Pencil coordinates are U then V."""
    if kind == 'projective':
        # 1, X, Y, XY in F_2[X,Y]/(X^2,Y^2).
        return (0, 1, 0, 4), (0, 0, 1, 2)
    if kind == 'nonsplit':
        return (0, 0, 2, 3), (0, 0, 1, 2)  # t^2 + t + 1
    eye = identity(size)
    if kind == 'right':  # size 0 is the trivial module
        z = (0,) * (size + 1)
        return z + eye, z + tuple(x << 1 for x in eye)
    z = (0,) * size
    if kind == 'left':
        return z + eye + (0,), z + (0,) + eye
    j = eye[1:] + (0,)
    if kind == 'one':
        return z + j, z + eye
    if kind == 'two':
        return z + eye, z + j
    if kind == 'three':
        return z + eye, z + add(eye, j)
    raise ValueError(kind)


def actions(parts):
    a, b = (diagonal(mats) for mats in zip(*(block(*p) for p in parts)))
    n = len(a)
    zero = (0,) * n
    require(mul(a, a) == mul(b, b) == zero and mul(a, b) == mul(b, a), parts)
    diff = (zero, a, b, add(add(a, b), mul(a, b)))
    act = tuple(add(identity(n), x) for x in diff)
    for g, h in product(range(4), repeat=2):
        require(mul(act[g], act[h]) == act[g ^ h], (parts, g, h))
    return diff, act


def fixed(a, b):
    # A u=0, B u=A v. Retain u only.
    n = len(a)
    return eliminate(a + tuple(y ^ (x << n) for x, y in zip(a, b)), n)


def zigzag(a, b, m):
    n = len(a)

    def equations():
        yield from a
        for i in range(m):
            for x, y in zip(a, b):
                yield (y ^ (x << n)) << (n * i)
        for y in b:
            yield y << (m * n)

    return eliminate(equations(), n)


def bar_image(act, m):
    """Project normalized bar cocycles onto the three constant words.

    The first and last faces delete one argument, with the first acting
    on the value. Interior faces multiply adjacent entries; a zero entry
    kills a normalized cochain. Signs disappear in characteristic two.
    """
    n = len(act[0])
    slots = {(g,) * m: (g - 1) * n for g in LINES}
    for word in product(LINES, repeat=m):
        if word not in slots:
            slots[word] = n * len(slots)

    def equations():
        for w in product(LINES, repeat=m + 1):
            front = slots[w[1:]]
            tails = 1 << slots[w[:-1]]
            for i in range(m):
                g = w[i] ^ w[i + 1]
                if g:
                    tails ^= 1 << slots[w[:i] + (g,) + w[i + 2:]]
            for j, row in enumerate(act[w[0]]):
                yield (row << front) ^ (tails << j)

    return eliminate(equations(), 3 * n)


def joint_and_axes(diff, act, m):
    # H^m(C_2,M) uses the single nondegenerate m-word. The cyclic
    # coboundary matrix is g-1, including m=1. In the joint target the
    # three boundary choices are independent, not one common boundary.
    n = len(act[0])
    raw = bar_image(act, m)
    boundary = diagonal(diff[1:])
    # z is in image + boundaries iff raw(z + boundary*v) = 0 for some v.
    total = eliminate((x ^ (combine(x, boundary) << (3*n)) for x in raw), 3*n)
    joint = 3*n - len(total) - rank(boundary)
    axes = []
    for i in range(3):
        # Rotate blocks so the requested axis occupies the low bits.
        k = i*n
        axes.append(eliminate(((x >> k) ^ ((x % (1 << k)) << (3*n-k))
                               for x in total), n))
    separate = sum(n - len(eq) - rank(a) for eq, a in zip(axes, diff[1:]))
    require(0 <= joint <= separate, ('ranks', m, joint, separate))
    return separate, joint, axes


def predicted(parts, g, m):
    direction = ('one', 'two', 'three')[g-1]
    return sum((k == 'right' and m < l) or (k == direction and l >= 2)
               for k, l in parts)


def gap(parts, m):
    return 2 * parts.count(('right', m)) + parts.count(('right', m-1))


def examples():
    yield [('right', 0)]
    yield [('projective', 4)]
    yield [('nonsplit', 2)]
    for l in range(1, 7):
        for kind in ('right', 'left', 'one', 'two', 'three'):
            yield [(kind, l)]
    yield [('right', 0), ('right', 1), ('right', 2), ('right', 2)]
    yield [('one', 3), ('two', 2), ('three', 2), ('right', 3)]
    yield [('projective', 4), ('nonsplit', 2), ('right', 4), ('left', 1)]


def run():
    modules = chains = bars = comparisons = 0
    for parts in examples():
        modules += 1
        diff, act = actions(parts)
        n = len(act[0])
        for m in range(1, CHAIN_MAX + 1):
            if m <= BAR_MAX:
                separate, joint, axes = joint_and_axes(diff, act, m)
                require(separate - joint == gap(parts, m),
                        ('joint deficit', parts, m, separate, joint))
                bars += 1
            for g, h in product(LINES, repeat=2):
                if g == h:
                    continue
                a, b = diff[g], diff[h]
                inv = fixed(a, b)
                lift = zigzag(a, b, m)
                require(subset(lift, inv) and not any(mul(lift, a)),
                        ('containment', parts, g, h, m))
                d = len(lift) - len(inv)
                require(d == predicted(parts, g, m), ('profile', parts, g, h, m, d))
                chains += 1
                if m <= BAR_MAX:
                    axis = axes[g-1]
                    require(len(axis) == len(lift) and subset(lift, axis),
                            ('bar vs zigzag', parts, g, h, m))
                    comparisons += 1
    print(f'PASS F2: {modules} modules; {chains} ordered zigzag tests (m=1..{CHAIN_MAX})')
    print(f'PASS normalized bar: {bars} joint rank gaps (m=1..{BAR_MAX}); '
          f'{comparisons} full axis comparisons')


def negative():
    # Deliberately drop the a_(m-1) term. On R_2 in degree 3 it is essential.
    parts = [('right', 2)]
    separate, joint, _ = joint_and_axes(*actions(parts), 3)
    if (separate, joint) != (3, 2):
        print('ERROR: unexpected control ranks', file=sys.stderr)
        return 2
    wrong = 2 * parts.count(('right', 3))
    if separate - joint != wrong:
        print('EXPECTED REJECTION: R_2 in degree 3 needs the previous-size term',
              file=sys.stderr)
        return 1
    print('ERROR: false prediction escaped', file=sys.stderr)
    return 2


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-fixture', action='store_true')
    if parser.parse_args().negative_fixture:
        sys.exit(negative())
    run()
