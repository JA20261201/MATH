#!/usr/bin/env python3
"""Exact certificate for the two-bit XOR construction. Python 3.9+, no packages.

Run: python3 verify_xor_rank.py
All calculations in the polynomial checks take place in Z[t]. The program
also checks concrete matrices by a second implementation using fractions.
For the lower bound it checks only the constants in the proof in Section 4.
"""
from fractions import Fraction as F
from itertools import product
from math import sqrt

I = range(4)
CELLS = list(product(I, repeat=3))
BITS = list(product(range(2), repeat=3))
MAX_ERROR_NORM = F(5, 8)  # For D >= 4. The relative budget is this divided by D.
TWO_BIT_LIMIT = MAX_ERROR_NORM / 4


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


# Integer polynomials in increasing degree order. Tuples may have trailing zeros.
def add(*polys):
    out = [0] * max(map(len, polys))
    for p in polys:
        for j, c in enumerate(p):
            out[j] += c
    return tuple(out)


def mul(*polys):
    out = (1,)
    for p in polys:
        nxt = [0] * (len(out) + len(p) - 1)
        for j, a in enumerate(out):
            for k, b in enumerate(p):
                nxt[j + k] += a * b
        out = tuple(nxt)
    return out


def scale(k, p):
    return tuple(k * x for x in p)


def mono(j, c=1):
    return (0,) * j + (c,)


def at(p, t):
    v = 0
    for x in reversed(p):
        v = v * t + x
    return v


def det2(a, b, c):
    return add(mul(a, c), scale(-1, mul(b, b)))


def det3(M):
    a, b, c = M
    return sum(a[i] * (b[(i+1) % 3] * c[(i+2) % 3]
                       - b[(i+2) % 3] * c[(i+1) % 3]) for i in range(3))


def factors(e):
    """Return the core weights, 4X, 16Y, 2p, 8r in the notation of the note."""
    P = (0, 1, 0, 1)
    Z = (0, -1, 2, 1)
    twice_V = (3, 1, 1, -1)
    h = (1, 1, -1, -1)
    w = (1, -1, -1, 1)
    f = (0, 1, 0, -e)
    core = [(0, -2), (1, 0, 1), (0, e-1), (-e, 0, 1)]
    if e == 0:
        a, b4, c16 = (1, 2, -1, 0), (1, 0, 1, 0), (-1, 2, 1, 0)
        p = [(2*u, 2*v, 0, 0, z) for u, v, z in
             zip((4, 1, 4, 1), w, (1, 0, 1, 0))]
        r = [(8*v, 0, 0, 0, z) for v, z in zip(w, (1, 14, -1, 16))]
    else:
        a, b4, c16 = (-2, 2, 3, -1), (4, 4, 0, 0), (16, 0, 16, 0)
        p = [(2*v, 0, 2*z) for v, z in zip(w, (0, 4, 0, 0))]
        r = [(8*v, 0, 8*z) for v, z in zip(w, (-3, 1, 3, -1))]
    X, Y = [], []
    for i in I:
        X.append([add((4*P[i],), scale(-4*h[i], f), mono(4, 4*a[i])),
                  (4*Z[i], 0, -4*h[i], 0, b4[i])])
        Y.append([add((16*P[i],), scale(8*h[i], f)),
                  (8*twice_V[i], 0, 8*h[i], 0, c16[i])])
    return core, X, Y, p, r


def polynomial_proof(e):
    core, X, Y, p, r = factors(e)
    # det(M0 + u M1) = C + B u + A u^2. Opposite signs give two real roots.
    a, b, c, d = core
    constant = det2(a, b, c)
    leading = det2(b, c, d)
    check(constant == (-1, 0, -2*e, 0, -1), "pencil constant")
    check(leading == (-e, 0, 0, 0, 1), "pencil leading")
    # For each allowed t, the two augmented matrices have nonzero minors.
    # Computing with 4X,2p multiplies the first minor by 32.
    # Computing with 16Y,8r multiplies the [2Y | r] minor by 512.
    step = 8 if e else 16
    for t in range(0, 16*512, step):
        dx = det3([[at(z, t) for z in X[i]+[p[i]]] for i in range(3)])
        dy = det3([[at(z, t) for z in Y[i]+[r[i]]] for i in range(3)])
        check(dx % (32*step) == 32*(2 if e else 8), ("X minor", e, t))
        check(dy % (512*16) == 512*8, ("Y minor", e, t))
    values = {}
    for i, j, k in CELLS:
        terms = [mul(core[l+m+n], X[i][l], X[j][m], Y[k][n])
                 for l, m, n in BITS]
        terms.append(mul(mono(2*e, 4), p[i], p[j], r[k]))
        v = add(*terms)  # v = 512 times one entry of U
        check(len(v) == 15, "degree bound")
        check(v[2] == 512 * int(i ^ j == k) and v[3] == 0, ("target", e, i, j, k))
        check((2**e * v[0]) % 512 == 0 and (2**e * step*v[1]) % 512 == 0,
              ("precision", e, i, j, k))
        for s in range(4, 15):
            check((v[s]*step**(s-4)) % (512*2**e) == 0,
                  ("tail", e, i, j, k, s))
        values[i, j, k] = v
    table = []
    for s in range(15):
        vals = [v[s] for v in values.values() if v[s]]
        # A zero coefficient is recorded as None. Otherwise use its least valuation.
        table.append(min(((abs(x) & -abs(x)).bit_length()-1-9 for x in vals),
                         default=None))
    sq = [sum(v[0]**2 for v in values.values()),
          sum(2*v[0]*v[1] for v in values.values()),
          sum(v[1]**2 for v in values.values())]
    norms = [42, 0, 74] if e else [304, 0, 94]
    check(sq == [512**2*x for x in norms], ("squared norm", e))
    print("odd" if e else "even", "least valuations", table)
    print("     error numerator squared, increasing degree", norms)
    return values


def direct_entries(q):
    """Independent numerical expansion from the individual rows, using fractions."""
    t = 2**(q//2)
    s, z = t**2, t**4
    if q % 2 == 0:
        X = [(z-t, z//4-s), (2*z-t+1, -s-1), (t-z, z//4+s+2), (t+1, s+1)]
        Y = [(t//2, F(s+3, 2)-z//16), (t//2+1, F(s+1, 2)+z//8),
             (-t//2, F(1-s, 2)+z//16), (1-t//2, F(-s-1, 2))]
        p = [z//2+t+4, 1-t, z//2-t+4, t+1]
        r = [1+z//8, 7*z//4-1, -1-z//8, 1+2*z]
        a, b, c, d = -2*t, 1+s, -t, s
        alpha = 1
    else:
        w = t**3-t
        X = [(w-2*z, z-s), (2*z+w+1, z-s-1), (3*z-w, s+2), (1-z-w, s+1)]
        Y = [(-w//2, z+F(s+3, 2)), (1-w//2, F(s+1, 2)),
             (w//2, z+F(1-s, 2)), (1+w//2, F(-s-1, 2))]
        p = [1, 4*s-1, -1, 1]
        r = [1-3*s, s-1, 3*s-1, 1-s]
        a, b, c, d = -2*t, 1+s, 0, s-1
        alpha = s
    result = {}
    for i, j, k in CELLS:
        x, y = X[i]
        v, w = X[j]
        h, g = Y[k]
        part0 = a*x*v + b*(y*v+x*w) + c*y*w
        part1 = b*x*v + c*(y*v+x*w) + d*y*w
        result[i, j, k] = (F(part0*h+part1*g, 2) + F(alpha*p[i]*p[j]*r[k], 4))/s
    return result


def check_bound_constants():
    """Check the scalar inequalities used in Section 4, all with exact fractions."""
    # Each upper bound is largest at D=4 among D>=4. Check D=2 separately.
    for D, tau in [(2, F(1, 3)), (4, MAX_ERROR_NORM)]:
        # exp(tau) <= (1-tau/4)^(-4), by exp(-x) >= 1-x.
        check((1 - tau/4)**4 > F(1, 2), ("determinant estimate", D))
        check((1 + F(4, D-1))*tau**2 < 1, ("column separation", D))
        check(4*tau**2 < D, ("dyadic units", D))
    check(TWO_BIT_LIMIT == F(5, 32), "two-bit endpoint")


def check_instance(q, polys):
    t, Q = 2**(q//2), 2**q
    A = direct_entries(q)
    if q == 10:
        check(A[0, 0, 0] == 1 + F(17, 256) - 1024*36549806816287, "worked entry")
    norm2 = 0
    for key, v in polys.items():
        i, j, k = key
        check(A[key] == F(at(v, t), 512*t*t), ("two implementations", q, key))
        E = F(v[0]+t*v[1], 512*t*t)
        B = (A[key]-int(i ^ j == k)-E)/Q
        check((Q*A[key]).denominator == B.denominator == 1, ("integrality", q, key))
        norm2 += E*E
    check(norm2 < 16, "relative error bound")
    eps2 = norm2 / 16
    if q >= 8:
        check(eps2 <= TWO_BIT_LIMIT**2, ("two-bit rank-three interval", q))
    elif q == 7:
        check(eps2 > TWO_BIT_LIMIT**2, "q=7 construction lies outside the interval")
    return eps2


def main():
    check_bound_constants()
    polys = [polynomial_proof(e) for e in range(2)]
    precisions = [*range(7, 65), 127, 128, 511, 512]
    for q in precisions:
        eps2 = check_instance(q, polys[q % 2])
        if q == 8:
            check(eps2 == F(1523, 65536), "first even endpoint")
        if q == 9:
            check(eps2 == F(9493, 524288), "first odd endpoint")
        if q in [7, 8, 9, 10, 20, 32, 64]:
            print("q = %2d   relative Frobenius error = %.12g" % (q, sqrt(eps2)))
    print("PASS. Polynomial identities, rank certificates, Section 4 constants and",
          len(precisions), "exact instances.")


if __name__ == "__main__":
    main()
