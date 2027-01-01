"""Finite F4 replay of base-extended triangle-pencil restriction.

For B=F4[e]/e^s use the three cyclic lines with chart parameter t and
local algebras B[t]/(t^(m+1)-c_i). The source is B times the original
cohomology, not the span over the entire target algebra. All ranks
are computed over F4 from evaluated monomials and the original pencil.
No bundle classification or block-defect formula is used in measurement.
"""
import sys
from functools import lru_cache


MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)


def check(ok, context):
    if not ok:
        raise ArithmeticError(context)


def scale(c, x):
    """Multiply a packed F4 vector by c."""
    if c <= 1:
        return x if c else 0
    mask = ((1 << (2 * ((x.bit_length() + 1) // 2))) - 1) // 3
    a, b = x & mask, (x >> 1) & mask
    wx = b | ((a ^ b) << 1)
    return wx if c == 2 else wx ^ x


def rank(columns):
    """Compute F4 rank by doubling the family over the prime field."""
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


def inverse_series(s, mu):
    """Coefficients of (mu+e)^(-1) mod e^s (mu != 0)."""
    inv = INV[mu]
    c, answer = 1, []
    for _ in range(s):
        c = MUL[c][inv]
        answer.append(c)
    check(MUL[mu][answer[0]] == 1 and
          all(MUL[mu][answer[i]] == answer[i-1] for i in range(1, s)),
          "inverse series")
    return tuple(answer)


class Ring:
    """Basis t^j e^i (j<L and i<s) in B[t]/(t^L-c)."""

    def __init__(self, m, s, c):
        self.d = (m + 1) * s
        self.s = s
        self.l = m + 1
        self.c = c
        self.unit = tuple(1 << (2*j) for j in range(self.d))
        self.one = self.unit[0]
        self.t = self.unit[s]
        self.et = tuple(self.unit[i] for i in range(s))

    def monomial(self, j, i):
        """Reduce monomial t^j e^i. Need only j < 2L."""
        check(j < 2*self.l, ("t exponent", j))
        if i >= self.s:
            return 0
        if j < self.l:
            return self.unit[j*self.s+i]
        j -= self.l
        return sum(c << (2*(j*self.s+i+k))
                   for k, c in enumerate(self.c[:self.s-i]))

    def times_t(self, v):
        out = 0
        for h in range(self.d):
            c = (v >> (2*h)) & 3
            if c:
                j, i = divmod(h, self.s)
                out ^= scale(c, self.monomial(j+1, i))
        return out


@lru_cache(None)
def ring(m, s, c):
    return Ring(m, s, c)


def jordan(parts):
    """Input pairs (eigenvalue, length); output packed columns."""
    cols = []
    for eigen, length in parts:
        for j in range(length):
            i = len(cols)
            cols.append((eigen << (2*i)) ^ ((1 << (2*i-2)) if j else 0))
    return tuple(cols)


# On the respective lines x=0, y=0, z=0, (a,b)=(y,z),(z,x),(x,y).
# Coordinates respectively (0,1,t), (t,0,1), (1,t,0).
ROT = ((0, 1, 2), (2, 0, 1), (1, 2, 0))


@lru_cache(None)
def boundary_columns(j, r, axis):
    """Original pencil [[xI,zI,0],[0,yI,xI],[yJ,0,zI]]."""
    cols = []
    h = len(j)
    t = 2*r.d*h
    for i in range(h):
        for v in r.unit:
            x, y, z = ((0, v, r.times_t(v))[i] for i in ROT[axis])
            jy = 0
            for q in range(h):
                jy ^= scale((j[i] >> (2*q)) & 3, y) << (2*r.d*q)
            k = 2*r.d*i
            cols.extend(((x << k) ^ (jy << (2*t)),
                         (z << k) ^ (y << (k+t)),
                         (x << (k+t)) ^ (z << (k+2*t))))
    return tuple(cols)


def scalar_eval(r, axis, a, b, c, e):
    """Evaluate x^a y^b z^c e^e on the chosen line (a+b+c=m)."""
    exp = (a, b, c)
    # index at which x,y,z corresponds to 0, 1, t respectively.
    null = ROT[axis].index(0)
    tp = ROT[axis].index(2)
    return 0 if exp[null] else r.monomial(exp[tp], e)


@lru_cache(None)
def measure(j, m, s, mu):
    """Local homology dim minus joint image dim, over F4.

    The loop multiplier c_1 c_2 c_3 is (mu+e)^(-1), so the cycle equation
    corresponds to J-(mu+e)I. Global cycles have only bottom coefficients
    by generic invertibility of the pencil. For each F4 monomial
    coefficient, evaluate all its B multiples. Include the full set of
    local boundaries before taking the quotient.
    """
    h = len(j)
    b = ring(m, s, (1,) + (0,)*(s-1))
    rs = (ring(m, s, inverse_series(s, mu)), b, b)
    bottom = 3*h*sum(r.d for r in rs)
    width = 3*h
    boundaries = []
    base = 0
    globals_ = [0]*(width*s*((m+1)*(m+2)//2))
    for axis, r in enumerate(rs):
        boundaries.extend(v << (2*base) for v in boundary_columns(j, r, axis))
        index = 0
        for a in range(m+1):
            for b in range(m-a+1):
                c = m-a-b
                for e in range(s):
                    v = scalar_eval(r, axis, a, b, c, e)
                    for i in range(width):
                        globals_[index] ^= v << (2*(base+i*r.d))
                        index += 1
        check(index == len(globals_), "monomial count")
        base += width*r.d
    boundary_rank = rank(boundaries)
    joint_rank = rank(boundaries+globals_)
    check(bottom-boundary_rank == h*sum(r.d for r in rs), "local rank")
    check(boundary_rank <= joint_rank <= bottom, "global image rank")
    return 2*bottom-boundary_rank-joint_rank


def baseline(parts, m, s):
    return 3*sum(l for _, l in parts)*(m+1)*s


def recover(values):
    """Values indexed by s>=1, with an implicit 0 at s=0."""
    slopes = [b-a for a, b in zip([0]+values, values)]
    slopes.append(0)
    check(all(a >= b >= 0 for a, b in zip(slopes, slopes[1:])), "slopes")
    return {i+1: a-b for i, (a, b) in enumerate(zip(slopes, slopes[1:])) if a > b}


A = ((2, 1), (2, 3))
B = ((2, 2), (2, 2))


def main(args):
    if args not in ([], ["--negative-fixture"]):
        return 2
    check(all(scale(a, b) == MUL[a][b] for a in range(4) for b in range(4)), "F4")
    if args:
        # The proposed assertion that first-order equality forces equality
        # at every order fails at order two, with the same m and eigenvalue.
        if measure(jordan(A), 1, 1, 2) == measure(jordan(B), 1, 1, 2):
            if measure(jordan(A), 1, 2, 2) != measure(jordan(B), 1, 2, 2):
                print("EXPECTED REJECTION: first-order equality fails to persist at order two",
                      file=sys.stderr)
                return 1
        return 2

    cases = (A, B, ((2, 4),), ((2, 2), (2, 1), (2, 1)),
             ((2, 1),)*4, ((3, 1), (3, 3)), ((2, 3), (3, 1)))
    tested = recovered = 0
    for m in range(1, 5):
        for parts in cases:
            j = jordan(parts)
            for mu in (1, 2, 3):
                values = []
                for s in range(1, 5):
                    value = measure(j, m, s, mu)-baseline(parts, m, s)
                    expected = sum(min(s, l) for a, l in parts if a == mu)
                    check(value == expected, ("joint value", m, parts, mu, s, value))
                    tested += 1
                    values.append(value)
                observed = recover(values)
                wanted = {i: parts.count((mu, i)) for i in range(1, 5) if (mu, i) in parts}
                check(observed == wanted, ("recovery", m, parts, mu, observed))
                recovered += 1
    print(f"PASS base change: {tested} joint F4 matrix comparisons; {recovered} Jordan profiles recovered")
    pairs = []
    for s in range(1, 5):
        pairs.append(tuple(measure(jordan(parts), 1, s, 2)-baseline(parts, 1, s)
                           for parts in (A, B)))
    check(pairs == [(2, 2), (3, 4), (4, 4), (4, 4)], pairs)
    print("PASS equal at order one; unequal at order two:", pairs)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
