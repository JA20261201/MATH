"""Exact polynomial checks for weighted Walsh interpolation (standard library)."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import factorial, lcm, prod


def odd_part(n):
    return n // (n & -n)


def scales(r):
    # K is the largest integer whose cube divides N.
    n = odd_part(factorial(r - 1))
    rest, k = n, 1
    for p in range(3, r, 2):
        while rest % (p**3) == 0:
            rest //= p**3
            k *= p
    return n, k, n // k


def check(nodes, k, scale, asymmetric=False):
    r = len(nodes)
    # Index r denotes j. Each factor lists (coordinate, power of t, coefficient).
    coeff = defaultdict(Fraction)
    for index, b in enumerate(nodes):
        weight = Fraction(1, prod(b - a for a in nodes if a != b))
        shift = 2**(index + 1) if asymmetric else 1
        c, d = Fraction(shift, k), Fraction(1, shift * k)
        x = [(index, 1, 1), (index, 0, -b), (r, 0, c)]
        y = [(index, 1, 1), (index, 0, -b), (r, 0, d)]
        z = [(index, 0, 1)] + [
            (r, h, weight * b**(r + 1 - h) / (c * d)) for h in range(r + 2)
        ]
        for (i, a, u), (j, e, v), (l, f, w) in product(x, y, z):
            coeff[i, j, l, a + e + f] += Fraction(u * v * w, r + 1)

    # Sum before testing denominators, especially in the shared j ⊗ j ⊗ j entry.
    required, bits = 1, 0
    for i, j, l in product(range(r + 1), repeat=3):
        for h in range(r + 4):
            raw = coeff.get((i, j, l, h), 0)
            is_target = h == 2 and i == j == l
            if not raw and not is_target:
                continue
            value = scale * raw
            required = lcm(required, odd_part(raw.denominator))
            bits = max(bits, value.denominator.bit_length() - 1)
            expected = Fraction(scale, r + 1) if is_target else 0
            if odd_part(value.denominator) != 1 or (2 <= h <= r + 1 and value != expected):
                raise AssertionError((r, asymmetric, i, j, l, h, value))
    if required != scale:
        raise AssertionError((r, asymmetric, required, scale))
    print(f"PASS r={r}, asymmetric={asymmetric}, K={k}, L={scale}, denominator=2^{bits}")
    return bits, coeff


def error_polynomial(coeff):
    # Walsh cubes have squared norm 16^3. The XOR table has squared norm 16^2.
    a = b = c = Fraction(0)
    for i, j, l in product(range(16), repeat=3):
        u, v = (coeff.get((i, j, l, h), 0) for h in (0, 1))
        a += 16 * u**2
        b += 32 * u * v
        c += 16 * v**2
    if (a, b, c) != (Fraction(552754777810703984261677351703, 509048572032000),
                     0, Fraction(119200376319231601624103, 6596029440)):
        raise AssertionError((a, b, c))
    # Both contributions decrease strictly with t, and m jumps at q=307.
    if not (a + c * 2**44 > 2**88 and a + c * 2**46 < 2**92):
        raise AssertionError("Unexpected relative error threshold")
    return a, c


def original_coordinates(nodes, k, scale, q, a, c):
    """Recompute entries directly, independently of the coefficient expansion."""
    Q = 2**q
    t = 2**((q + 38) // 15)
    signs, terms = [], []
    for i, b in enumerate(nodes, 1):
        signs.append([(-1)**((i & x).bit_count()) for x in range(16)])
        w = Fraction(1, prod(b - h for h in nodes if h != b))
        series = sum(t**h * b**(16 - h) for h in range(17))
        table = {}
        for x, y, z in product((-1, 1), repeat=3):
            u = (t-b)*x + Fraction(1, k)
            v = (t-b)*y + Fraction(1, k)
            raw = Fraction(scale, 16*t*t) * u*v * (z + w*k*k*series)
            high = Fraction(scale*t**15, 16*Q) * w * (k*k*x*y*(t-b) + k*(x+y))
            table[x, y, z] = raw, high
        terms.append(table)
    energy = Fraction(0)
    for x, y, z in product(range(16), repeat=3):
        pairs = [entry[s[x], s[y], s[z]] for s, entry in zip(signs, terms)]
        A, B = map(sum, zip(*pairs))
        if (Q*A).denominator != 1 or B.denominator != 1:
            raise AssertionError((q, x, y, z))
        energy += (A - scale*int(x ^ y == z) - Q*B)**2
    relative = energy / (scale**2 * 16**2)
    if relative != (a + c*t*t) / t**4 or (relative < 1) != (q >= 307):
        raise AssertionError((q, relative))
    print(f"PASS 4096 entries at q={q}, squared relative error = {relative}")


def rational_fifteen():
    nodes = [0] + [s * b for b in (1, 2, 3, 4, 6, 8, Fraction(4, 3)) for s in (1, -1)]
    k = 3 * 5 * 7
    scale = k**2 * 11 * 13
    bits, coeff = check(nodes, k, scale)
    if bits != 24 or scale != 1_576_575:
        raise AssertionError((bits, scale))
    # All residues. Adding 15 to q lifts m by 1 and preserves both divisibilities.
    for q in range(32, 47):
        m = (q + bits + 14) // 15
        if 2 * m + bits > q or 15 * m < q + bits:
            raise AssertionError((q, m, bits))
    a, c = error_polynomial(coeff)
    for q in (32, 306, 307):
        original_coordinates(nodes, k, scale, q, a, c)


if __name__ == "__main__":
    for size in (3, 7, 15, 31):
        n, k, scale = scales(size)
        print(f"N={n}", end=" ")
        check(range(size), k, scale)
    check(range(7), 1, 45, asymmetric=True)
    rational_fifteen()
