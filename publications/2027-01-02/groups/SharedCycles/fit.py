"""Exact finite tests of C336 phase fitting and the window hypotheses.

Run: python3 -I -B fit.py [--negative-control]
No floating point, residue scan, or loop proportional to r. Not a proof
of the universal approximation statement or a test of the module itself.
"""
from math import isqrt
import sys


def check(ok, name):
    if not ok:
        raise ValueError(name)


def fit(q, r, b, negative=False):
    check(q >= 2 and b >= 100 and r >= q * (10**6 * (q*b)**3)**2,
          'size hypotheses')
    # M^2 = rb/(qb-1); sqrt(A) = 2bQM.
    h = q*b - 1
    start = 1 + isqrt((r*b - 1)//h)
    check(h*(start-1)**2 < r*b <= h*start**2, 'ceil M')
    A = 4*r*b*h
    c = 1 + isqrt(A-1)
    # Integer z = b*target - m0 must lie in sqrt(A)+[1,2].
    # At a square, both endpoints count, so take the earlier residue.
    m0, z = min((start + (-start-v) % b, v)
                for v in (c+1, c+2) if (v-2)**2 <= A <= (v-1)**2)
    target, rem = divmod(m0+z, b)
    check(rem == 0 and start <= m0 < start+b, 'first interval')
    check((b*target-m0-2)**2 <= A <= (b*target-m0-1)**2,
          'initial gap')

    def crosses(i):
        # E(m) - Delta = r/m + qm - (target+i); clear denominators.
        m = m0 + b*i
        return 4*q*b*(r + q*m*m - (target+i)*m) + m >= 0

    check(not crosses(0), 'initial phase already crossed')
    # E is increasing on [M,infinity). Bracket then bisect.
    lo, hi = 0, 1
    while not crosses(hi):
        lo, hi = hi, 2*hi
        check(hi <= r, 'failed to bracket')
    while hi-lo > 1:
        mid = (hi+lo)//2
        if crosses(mid):
            hi = mid
        else:
            lo = mid
    if negative:
        hi -= 1  # Deliberately select the last pre-crossing lattice point.
    check(crosses(hi) and not crosses(hi-1), 'first crossing')
    m = m0 + b*hi
    ell = (r+m-1)//m
    k = ell*m-r
    check(ell+q*m == target+hi and 0 <= k < m, 'ceiling identity')
    check(m <= 8*q*b*k and 4*q*b*k <= m, 'gap bounds (strong upper)')
    check(m-b <= b*(q*m-ell) <= 2*m+b, 'slope bounds')
    check(r <= q*m*m and q*(b*m)**2 <= r*(b+2)**2, 'size of m')
    return m, ell, k, c*c == A, z-c


def window(q, r, b, g, m, ell, k):
    check(g >= 1 and q*(100*q*b*g)**2 <= r, 'g hypothesis')
    W, d = ell*m-r+2, q*m+1
    L = ell*d-q*r
    check(m >= 100*q*b*g and ell > 0, 'size input')
    check(g+2 <= W == k+2 and 4*W+2*g <= m, 'window lengths')
    check(L == ell+q*k and L >= 2*g+2, 'window cap')
    check(0 < d-L-2*g <= L, 'residual')
    check(m+2*g+2 <= m+4*g, 'state budget')


def cases():
    # Here qb-1 = 111^2, ceil M = -1 mod 101 and sqrt(A) = 0 mod 101.
    # Thus the 1/b endpoint comes first, unlike the integral-M grid.
    U = 10**6*(122*101)**3
    yield 122, 101*(111*U+109)**2, 101, False
    # q and the base prime of q. Include g and u equality boundaries,
    # square M and immediate neighbours, same-prime powers and large b.
    for q, p in ((2, 2), (3, 3), (4, 2), (5, 5), (8, 2), (9, 3),
                 (17, 17), (125, 5), (1024, 2), (2**61, 2)):
        for b in (100, 101, 127, 256, 997, 10**6, 10**18+3):
            U = 10**6*(q*b)**3
            base = q*U**2
            B = b*(q*b-1)
            sq = B*(1+isqrt(base//B))**2
            for r in (base, base+1, q*(U+1)**2-1, sq-1, sq, sq+1):
                yield q, r, b, False
            power = p
            while power < base:
                power *= p
            for r in (power, power*p, power**3):
                yield q, r, b, True


def main():
    check(sys.argv[1:] in ([], ['--negative-control']), 'invalid arguments')
    fits = powers = windows = boundaries = 0
    ends = [0, 0]
    for q, r, b, is_power in cases():
        m, ell, k, square, endpoint = fit(q, r, b, len(sys.argv) == 2)
        fits += 1
        powers += is_power
        if square:
            ends[endpoint-1] += 1
        limit = isqrt(r//q)//(100*q*b)
        check(q*(100*q*b*(limit+1))**2 > r, 'maximal g')
        for g in (1, 2, limit//2, limit-1, limit):
            window(q, r, b, g, m, ell, k)
            windows += 1
            boundaries += q*(100*q*b*g)**2 == r
    check(min(ends) > 0 and boundaries > 0, 'endpoint coverage')
    print('PASS fits=%d same_prime_powers=%d windows=%d g_equalities=%d '
          'phase_endpoints=%d,%d' % (fits, powers, windows, boundaries, *ends))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
