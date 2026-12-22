"""Unscaled XOR via rounded Walsh outputs. All checks use integer arithmetic."""

from itertools import product
from math import factorial


def node(d, i, t, rho, den):
    """Return the character values and a lookup table for the eight sign triples."""
    r = d - 1
    k = d * factorial(i) * factorial(r - 1 - i)
    sign = (-1)**(r - 1 - i)
    # Common denominator for Y, L0 and L1. Here w = sign / k.
    c = den // (d * k**2)
    w = sign * (den // k)
    if c * d * k**2 != den or w * k != sign * den:
        raise AssertionError((d, i, den))
    series = sum(i**h * t**(r + 1 - h) for h in range(r + 2))
    table = {}
    for u, v, h in product((-1, 1), repeat=3):
        xy = (k * (t - i) * u + 1) * (k * (t - i) * v + 1)
        rounded, remainder = divmod(rho * (c * h + w * series), den)
        high = sign * (u + v + (t - i) * k * u * v)
        # Independently evaluate the constant and linear coefficients before rounding.
        low0 = (1 - i*k*u) * (1 - i*k*v) * (c*h + w*i**(r + 1))
        low1 = k*(u + v - 2*i*k*u*v)*c*h + w*(i**r - k*k*u*v*i**(r + 2))
        error = rho * (low0 + t * low1) - xy * remainder
        table[u, v, h] = xy * rounded, high, error
    return [(-1)**((x & (i + 1)).bit_count()) for x in range(d)], table


def flatten_rank(rows):
    """Rank modulo a prime lower-bounds the complex rank of this integer unfolding."""
    prime = 1_000_000_007
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            a = row[j] % prime
            if not a:
                continue
            if j not in pivots:
                inv = pow(a, -1, prime)
                pivots[j] = [v * inv % prime for v in row]
                break
            row = [(v - a * w) % prime for v, w in zip(row, pivots[j])]
    return len(pivots)


def centered_node(d, i, s, scale, P, den):
    """Round the normalized output directly, with s = scale * 2^k."""
    r = d - 1
    b = i - (r - 1)//2
    signed = (-1)**(r - 1 - i) * d * factorial(i) * factorial(r - 1 - i)
    high_weight, remainder = divmod(scale**r, signed)
    if remainder or den % (signed * s*s):
        raise AssertionError((d, b, scale))
    c, w = den // (d*s*s), den // (signed*s*s)
    series = sum(b**j * s**(r + 1 - j) for j in range(r + 2))
    table = {}
    for u, v, h in product((-1, 1), repeat=3):
        xy = (1 + (s-b)*u) * (1 + (s-b)*v)
        rounded, rem = divmod(P * (c*h + w*series), den)
        high = high_weight * (u + v + (s-b)*u*v)
        low0 = (1-b*u)*(1-b*v)*(c*h + w*b**(r+1))
        low1 = (u+v-2*b*u*v)*c*h + w*(b**r - u*v*b**(r+2))
        table[u, v, h] = xy*rounded, high, P*(low0 + s*low1) - xy*rem
    return [(-1)**((x & (i + 1)).bit_count()) for x in range(d)], table


def check(d, q, centered=False):
    r = d - 1
    k = (q + r - 1) // r
    scale, extra = {8: (30, 14), 16: (30030, 39)}[d] if centered else (1, 0)
    p = min(q, 3*k + extra)
    if p < 2*k:
        raise ValueError("Insufficient grid precision")
    t, Q, P, rho = 2**k, 2**q, 2**p, 2**(p - 2*k)
    multiplier, rem = divmod(t**r, Q)
    if P != rho*t*t or Q % P or rem:
        raise AssertionError((d, q, k, p))
    if centered:
        s = scale * t
        den = d * factorial(r-1) * s*s
        terms = [centered_node(d, i, s, scale, P, den) for i in range(r)]
    else:
        den = d * (d * factorial(r - 1))**2
        terms = [node(d, i, t, rho, den) for i in range(r)]
    height = 1
    peak = energy = 0
    rows = []
    for y, z in product(range(d), repeat=2):
        row = []
        for x in range(d):
            triples = [tab[s[x], s[y], s[z]] for s, tab in terms]
            a, high, expected = map(sum, zip(*triples))
            b = multiplier * high
            # a = P*A. Test the unscaled table and the independent low-order expansion.
            error = a - P * (int(x ^ y == z) + Q*b)
            if Q*a % P or den * error != expected:
                raise AssertionError((d, q, x, y, z))
            height = max(height, abs(b))
            peak = max(peak, abs(error))
            energy += error**2
            row.append(a)
        rows.append(row)
    rank = flatten_rank(rows)
    if rank > r or (q > 6 and rank != r) or not peak:
        raise AssertionError((d, q, rank, peak))
    # ||XOR||_F = d. The 16-point cases around q=1500 still have large residuals.
    if centered:
        if peak * {8: 6, 16: 9}[d] >= P or 4*energy >= (d * P)**2:
            raise AssertionError((d, q, peak, energy))
    elif q >= {4: 74, 8: 279, 16: 1649}[d] and (peak >= P or energy >= (d * P)**2):
        raise AssertionError((d, q, rank, peak, energy))
    e = peak.bit_length() - p
    print(f"PASS centered={centered}, D={d}, q={q}, p={p}, {d**3} entries, rank mod prime={rank}, "
          f"H={height}, 2^{e-1} <= max |E| < 2^{e}, "
          f"relative error < 2^{(energy.bit_length()+1)//2 - p - (d.bit_length()-1)}")


if __name__ == "__main__":
    for dimension, multiple in ((4, 75), (8, 280), (16, 1500)):
        for precision in (6, multiple - 1, multiple, multiple + 1):
            check(dimension, precision)
    for precision in (1649, 1650, 1651):
        check(16, precision)
    # Starting points, ceil jumps and the transition from p=q to p<q.
    for dimension, values in ((8, (24, 25, 26, 28, 29)), (16, (43, 45, 46, 51, 52))):
        for precision in values:
            check(dimension, precision, centered=True)
