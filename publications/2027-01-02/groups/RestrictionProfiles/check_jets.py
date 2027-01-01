"""Finite F_2 tests for jet restrictions; no decomposition is used in measurement.

Polynomials are bit masks (bit i = coefficient of t^i); matrix columns are
binary vectors. A vector polynomial stores consecutive blocks of n bits.
"""
from collections import Counter
from functools import cache
import sys


def require(ok, data):
    if not ok:
        raise ArithmeticError(data)


def degree(f):
    return f.bit_length() - 1


def rem(f, g):
    require(g > 0, g)
    while f and degree(f) >= degree(g):
        f ^= g << (degree(f) - degree(g))
    return f


def power(f, e):
    h = 1
    for _ in range(e):
        z = 0
        for j in range(f.bit_length()):
            if (f >> j) & 1:
                z ^= h << j
        h = z
    return h


def gcd(f, g):
    while g:
        f, g = g, rem(f, g)
    return f


def irreducibles(bound):
    for f in range(2, 1 << (bound + 1)):
        # Trial division by all monic polynomials through half the degree.
        if all(rem(f, h) for h in range(2, 1 << (degree(f) // 2 + 1))):
            yield f


def block(b):
    if b == ('F',):  # free, basis 1, X, Y, XY
        return (2, 0, 8, 0), (4, 8, 0, 0)
    kind, h, *root = b
    if kind == 'R':  # includes the trivial module at h=0
        x = [1 << i for i in range(h)] + [0]
        y = [0] + x[:-1]
        v = h
    elif kind == 'L':
        x = [1 << i for i in range(h)]
        y = [2 << i for i in range(h)]
        v = h + 1
    else:
        # B: multiplication by t modulo f^h, and the identity.
        # Root code 0 means the point at infinity (swapped t-primary block).
        f, = root
        p = power(f or 2, h)
        v = degree(p)
        x = [rem(2 << i, p) for i in range(v)]
        y = [1 << i for i in range(v)]
        if not f:
            x, y = y, x
    return tuple(tuple(z << len(a) for z in a) + (0,) * v for a in (x, y))


def matrices(blocks):
    x, y = [], []
    for b in blocks:
        a, c = block(b)
        off = len(x)
        x.extend(z << off for z in a)
        y.extend(z << off for z in c)
    return tuple(x), tuple(y)


def insert(pivots, z, witness=0):
    while z:
        j = z.bit_length() - 1
        if j not in pivots:
            pivots[j] = z, witness
            return None
        column, label = pivots[j]
        z ^= column
        witness ^= label
    return witness


@cache
def global_cycles(x, y, m):
    # Exact polynomial equation (X+tY)u(t)=0 through degree m+1.
    n = len(x)
    pivots, cycles = {}, []
    for i in range(m + 1):
        for j in range(n):
            z = (x[j] ^ (y[j] << n)) << (n * i)
            w = insert(pivots, z, 1 << (n * i + j))
            if w is not None:
                cycles.append(w)
    return tuple(cycles)


def reduce_vector(z, n, g):
    """Polynomial long division with n-bit coefficients."""
    d = degree(g)
    while z and (i := (z.bit_length() - 1) // n) >= d:
        top = z >> (i * n)
        for j in range(d + 1):
            if (g >> j) & 1:
                z ^= top << ((i - d + j) * n)
    return z


def measure(x, y, m, g, reverse=False):
    if reverse:
        x, y = y, x
    n, d = len(x), degree(g)
    if d == 0:
        return 0
    pivots = {}
    for i in range(d):
        for j in range(n):
            z = (x[j] ^ (y[j] << n)) << (n * i)
            insert(pivots, reduce_vector(z, n, g))
    r = len(pivots)
    for u in global_cycles(x, y, m):
        insert(pivots, reduce_vector(u, n, g))
    # ker(local operator) modulo boundaries and projected global cycles.
    defect = n * d - r - len(pivots)
    require(0 <= defect <= n * d - 2 * r, (m, g, r, defect))
    return defect


def formula(b, m, g, reverse):
    d = degree(g)
    if b[0] == 'F':
        return 0
    if b[0] == 'R':
        return max(0, d - max(0, m - b[1] + 1))
    if b[0] == 'L':
        return max(0, d - m - b[1] - 1)
    _, h, f = b
    if not f:
        f, reverse = 2, not reverse
    if reverse:
        f = int(bin(f)[2:][::-1], 2)
    return degree(gcd(power(f, h), g))


def recover(x, y):
    """Use just the matrices and their dimension. Only query degree m=2n."""
    n = len(x)
    m = 2 * n
    result = Counter()
    for f in [0, *irreducibles(n // 2)]:
        w = degree(f or 2)
        bound = n // (2 * w)
        z = [measure(x, y, m, power(f or 2, e), not f)
             for e in range(bound + 2)]
        for h in range(1, bound + 1):
            jump = 2 * z[h] - z[h - 1] - z[h + 1]
            require(jump >= 0 and jump % w == 0, (f, h, z))
            if jump:
                result['B', h, f] = jump // w
    # Only the t-primary blocks contribute a regular term on g=t^d.
    a = [measure(x, y, m, 1 << d)
         - sum(mult * min(b[1], d) for b, mult in result.items() if b[2] == 2)
         for d in range(3 * n + 3)]
    for l in range(-((n - 1) // 2), (n - 1) // 2 + 1):
        j = m + 1 + l
        jump = a[j - 1] - 2 * a[j] + a[j + 1]
        require(jump >= 0, (j, a))
        if jump:
            result['L' if l > 0 else 'R', abs(l)] = jump
    return result


def replay():
    roots = list(irreducibles(3))
    require(roots == [2, 3, 7, 11, 13], roots)
    small = [('F',)] + [('R', i) for i in range(6)] + [('L', i) for i in range(1, 6)]
    small += [('B', i, f) for f in [0, *roots] for i in (1, 2, 3)]
    mixed = [
        [('R', 0), ('R', 0), ('R', 1), ('L', 2), ('B', 2, 2)],
        [('R', 2), ('L', 1), ('B', 2, 7)],
        [('B', 1, 0), ('B', 2, 0), ('B', 1, 3), ('F',)],
        [('B', 1, 2), ('B', 1, 2), ('B', 2, 2), ('B', 1, 11)],
    ]
    count = 0
    # All monic polynomials of degrees 1..4, then larger primary/mixed tests.
    tests = list(range(2, 32)) + [power(7, 3), power(11, 2), 7 << 3, 1 << 9]
    for blocks in [[b] for b in small] + mixed:
        x, y = matrices(blocks)
        for m in (1, 2, 3, 5, 6):
            for g in tests:
                for rev in (False, True):
                    actual = measure(x, y, m, g, rev)
                    expected = sum(formula(b, m, g, rev) for b in blocks)
                    require(actual == expected, (blocks, m, g, rev, actual, expected))
                    count += 1
    for blocks in mixed:
        actual = recover(*matrices(blocks))
        expected = Counter(b for b in blocks if b != ('F',))
        require(actual == expected, (blocks, actual, expected))
    print(f"PASS: {count} F2 jet defects (both charts, including nonreduced probes)")
    print(f"PASS: {len(mixed)} mixed stable decompositions recovered at m=2n")


def mixed_support():
    # Two modules with identical single-point jet dimensions at degree m,
    # but different dimensions over divisors with mixed support.
    pure = mixed = 0
    roots = list(irreducibles(3))
    # Both affine charts cover the three rational points; also include
    # higher-degree closed points and arbitrary thickness up to four.
    for m in (1, 2, 3):
        a = matrices([('R', m + 1), ('R', m - 1)]
                     + [('B', 2, q) for q in (0, 2, 3)])
        b = matrices([('R', m)] * 2
                     + [('B', 1, q) for q in (0, 2, 3)] * 2)
        for rev in (False, True):
            for f in roots:
                for e in (1, 2, 3, 4):
                    g = power(f, e)
                    require(measure(*a, m, g, rev) == measure(*b, m, g, rev),
                            ("single support", m, g, rev))
                    pure += 1
            for e in (1, 2, 3):
                for h in (1, 2, 3):
                    for k in (0, 1, 2):
                        g = 0
                        p = power(3, h)
                        r = power(7, k)
                        for i in range(p.bit_length()):
                            if p & (1 << i):
                                g ^= r << (e + i)
                        delta = measure(*a, m, g, rev) - measure(*b, m, g, rev)
                        require(delta == -int(e == 1) - int(h == 1),
                                ("mixed support", m, g, rev, delta))
                        mixed += 1
                    # In particular g=t(t+1) (e=h=1,k=0) has gap -2.
    print(f"PASS: identical single-support jets ({pure} comparisons), "
          f"mixed-support gap ({mixed} comparisons)")


def main(args):
    if args == ['--negative-fixture']:
        x, y = matrices([('B', 2, 2)])
        reduced = measure(x, y, 1, 2)
        double = measure(x, y, 1, 4)
        if reduced == 1 and double == 2:
            print("EXPECTED REJECTION: reduced-point prediction fails on a double jet",
                  file=sys.stderr)
            return 1
        return 2
    if args:
        return 2
    replay()
    mixed_support()
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
