"""Finite F4 replay of the triangle pencil. Only Python's standard library is used.

Each probe is a finite algebra with a chosen frame and three coordinates.
A joint test uses ONE set of global coefficients for every component.
No normalization, bundle classification or Jordan profile formula is used
to compute the measured ranks.
"""
import sys
from functools import lru_cache


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


# Two bits encode a + b*w as a + 2*b, where w^2 = w+1. Addition is XOR.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def scale(c, x):
    """Multiply a packed vector by a field element."""
    if c <= 1:
        return x if c else 0
    mask = ((1 << (2 * ((x.bit_length() + 1) // 2))) - 1) // 3
    a, b = x & mask, (x >> 1) & mask
    wx = b | ((a ^ b) << 1)
    return wx if c == 2 else wx ^ x


def rank(columns):
    """Binary rank of the doubled family v,wv, divided by two."""
    pivots = {}
    for v in columns:
        for x in (v, scale(2, v)):
            while x:
                j = x.bit_length()
                if j not in pivots:
                    pivots[j] = x
                    break
                x ^= pivots[j]
    check(len(pivots) % 2 == 0, "odd binary rank")
    return len(pivots) // 2


class Ring:
    """Finite quotient of F4[u,v] with a specified monomial reduction."""

    def __init__(self, basis, relation=None):
        check(basis[0] == (0, 0), "constant")
        self.d = len(basis)
        self.unit = [1 << (2 * i) for i in range(self.d)]
        index = dict(zip(basis, self.unit))

        def reduce(i, j):
            if relation and (i, j) == (relation[0], 0):
                return scale(relation[2], index[0, relation[1]])
            return index.get((i, j), 0)

        self.u, self.v = reduce(1, 0), reduce(0, 1)
        self.table = [[reduce(i + k, j + h) for k, h in basis]
                      for i, j in basis]

    def mul(self, a, b):
        x = 0
        i = 0
        while a:
            if a & 3:
                j, y = 0, b
                while y:
                    if y & 3:
                        x ^= scale(MUL[a & 3][y & 3], self.table[i][j])
                    y >>= 2
                    j += 1
            i += 1
            a >>= 2
        return x


@lru_cache(None)
def fat(n):
    # F4[u,v]/(u,v)^n
    return Ring([(i, k - i) for k in range(n) for i in range(k + 1)])


@lru_cache(None)
def line(n):
    return Ring([(i, 0) for i in range(n)])


@lru_cache(None)
def node(a, b, c):
    # uv = u^(a+1) = v^(b+1) = 0; if c != 0, impose u^a = c v^b.
    basis = [(i, 0) for i in range(a + int(not c))]
    basis += [(0, j) for j in range(1, b + 1)]
    return Ring(basis, (a, b, c) if c else None)


def rotate(i, coords):
    return coords[-i:] + coords[:-i]


def smooth(i, value, length):
    # On the ith line, [0:1:value+u] up to cyclic permutation.
    r = line(length)
    return r, rotate(i, (0, 1, value ^ r.u))


def jordan(sizes, eigen):
    # Columns are packed F4 vectors.
    cols = []
    for length in sizes:
        for j in range(length):
            i = len(cols)
            cols.append((eigen << (2 * i)) ^ ((1 << (2 * i - 2)) if j else 0))
    return tuple(cols)


def apply(cols, v):
    out = 0
    for c in cols:
        out ^= scale(v & 3, c)
        v >>= 2
    check(v == 0, "matrix width")
    return out


A = jordan((1, 3), 2)
B = jordan((2, 2), 2)
C = jordan((4,), 2)
D = jordan((1, 3), 3)


def square_rank(j):
    n = tuple(v ^ (2 << (2 * i)) for i, v in enumerate(j))
    return rank(apply(n, v) for v in n)


@lru_cache(None)
def pencil(j, probe):
    """Columns of [[xI,zI,0],[0,yI,xI],[yJ,0,zI]] on a finite algebra."""
    r, (x, y, z) = probe
    s = len(j)
    cols = []
    for i in range(s):
        for e in r.unit:
            xe, ye, ze = (r.mul(t, e) for t in (x, y, z))
            jy = 0
            for h in range(s):
                jy ^= scale((j[i] >> (2*h)) & 3, ye) << (2*r.d*h)
            k, t = 2*r.d*i, 2*r.d*s
            cols.extend(((xe << k) ^ (jy << (2*t)),
                         (ze << k) ^ (ye << (k+t)),
                         (xe << (k+t)) ^ (ze << (k+2*t))))
    return tuple(cols)


@lru_cache(None)
def evaluate(probe, m):
    r, coords = probe
    powers = []
    for c in coords:
        row = [1]
        for _ in range(m):
            row.append(r.mul(row[-1], c))
        powers.append(row)
    x, y, z = powers
    return tuple(r.mul(r.mul(x[i], y[j]), z[m-i-j])
                 for i in range(m + 1) for j in range(m-i+1))


def measure(j, probes, m):
    """Full local ker/im dimension minus rank of the joint restriction.

    The polynomial top kernel is zero (generically invertible pencil), so
    evaluate all bottom monomials, then quotient by local boundaries.
    """
    size = 3 * len(j)
    bottom = intersection = 0
    boundaries = []
    global_cols = [0] * (size * ((m + 1) * (m + 2) // 2))
    for probe in probes:
        r, (x, y, z) = probe
        check(1 in (x, y, z), "frame")
        xyz = r.mul(x, r.mul(y, z))
        intersection += r.d - rank(r.mul(xyz, e) for e in r.unit)
        boundaries.extend(v << (2 * bottom) for v in pencil(j, probe))
        for i, value in enumerate(evaluate(probe, m)):
            for h in range(size):
                global_cols[size*i+h] ^= value << (2 * (bottom + h*r.d))
        bottom += size * r.d
    b = rank(boundaries)
    joint = rank(boundaries + global_cols)
    check(bottom - b == len(j) * intersection, ("local quotient", m, b))
    check(b <= joint <= bottom, ("image", joint, bottom))
    return 2 * bottom - b - joint


def special(m, value):
    # m+1 smooth zeros per line. With linear factors b+t*a in cyclic
    # coordinates, the product of all t is value. Matching requires
    # value * J v = v. Values 3,2,1 test eigenvalues w,w+1,1.
    return (smooth(0, 1, m), smooth(0, value, 1),
            smooth(1, 1, m + 1), smooth(2, 1, m + 1))


def cases():
    for i in range(3):
        for t in (1, 2, 3):
            for d in (1, 2, 4):
                yield "smooth", (smooth(i, t, d),)
        for a, b in ((1, 1), (2, 1), (2, 3), (4, 3)):
            for c in (0, 1, 2, 3):
                r = node(a, b, c)
                yield "node", ((r, rotate(i, (1, r.u, r.v))),)
        for n in (2, 3, 4):
            r = fat(n)
            for u, v in ((0, 0), (0, 2), (1, 3)):
                yield "plane", ((r, rotate(i, (1, u ^ r.u, v ^ r.v))),)
    for a in (1, 2, 3):
        for c in (0, 1, 2, 3):
            r, s = node(a, 2, c), fat(3)
            yield "mixed", ((r, (1, r.u, r.v)), (s, (s.u, 1, s.v)),
                            smooth(0, 2, 2), smooth(1, 1, 3), smooth(2, 3, 1))
    # Three distinct smooth points on each line; vary the subset retained.
    pts = tuple(smooth(i, t, 1) for i in range(3) for t in (1, 2, 3))
    for mask in range(1, 512):
        yield "reduced", tuple(p for i, p in enumerate(pts) if (mask >> i) & 1)


def main(args):
    if args not in ([], ["--negative-fixture"]):
        return 2
    check(all(scale(a, b) == MUL[a][b] for a in range(4) for b in range(4)), "F4")
    check((square_rank(A), square_rank(B)) == (1, 0), "nilpotent squares")
    if args:
        probes = special(1, 3)
        if measure(A, probes, 1) == measure(B, probes, 1) == 26:
            print("EXPECTED REJECTION: equal measured defects do not force equal square ranks",
                  file=sys.stderr)
            return 1
        return 2

    totals = {}
    for name, probes in cases():
        for m in ((1, 2) if name == "reduced" else (1, 2, 3, 5)):
            a, b = measure(A, probes, m), measure(B, probes, m)
            check(a == b, (name, probes, m, a, b))
            totals[name] = totals.get(name, 0) + 1
    print("PASS F4: nilpotent square ranks 1 and 0")
    print("PASS paired defects:", ", ".join(f"{k}={v}" for k, v in totals.items()))
    for m in range(1, 6):
        for value, offsets in ((3, (2, 2, 1, 0)), (2, (0, 0, 0, 2)), (1, (0, 0, 0, 0))):
            probes = special(m, value) if value != 1 else tuple(
                smooth(i, 1, m+1) for i in range(3))
            got = [measure(j, probes, m) for j in (A, B, C, D)]
            check(got == [12*(m+1) + d for d in offsets], ("matching", m, value, got))
    print("PASS 15 joint smooth divisors on four pencils (degrees 1..5)")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
