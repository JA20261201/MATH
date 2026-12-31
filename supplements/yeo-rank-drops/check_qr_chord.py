#!/usr/bin/env python3
"""Exact sanity checks for the two-exponent QR certificate, not a proof for matrices."""
from fractions import Fraction as F
from math import gcd


def log_box(n, terms=8):
    z = F(n - 1, n + 1)
    lo = sum((2 * z ** (2*k + 1) / (2*k + 1) for k in range(terms)), F(0))
    return lo, lo + 2 * z ** (2*terms+1) / ((2*terms+1) * (1-z*z))


def main():
    lo5, hi5 = log_box(5)
    lo3, _ = log_box(3)
    lo4, _ = log_box(4)
    assert F(160,100) < lo5 < hi5 < F(161,100)
    assert lo3 > F(109,100) and lo4 > F(138,100)
    plo, phi = 2*lo5-F(6,5), 2*hi5-F(6,5)
    assert 2 < plo < phi < F(202,100)
    tlo, thi = (plo-1)/2, (phi-1)/2
    assert F(9,5)**2 > 4 * thi
    C = 3 * 5**15
    N = 16*C
    assert C < 5**16 and N == 1464843750000
    assert [N//gcd(N,4**p) for p in [1,2,3]] == [4*C,C,C]
    assert (1-thi) * lo4 - (hi5-lo3) > F(1562,10000)
    print("Strict integer-modulus example: adjacent fails; nonadjacent succeeds;", N)
    checks = 0
    for l_num in range(1, 19):
        L = F(l_num, 5)
        for m in range(1, 13):
            for j in range(1, 16):
                t = F(j,16)
                v = m*t
                u = 2*L-v
                gate = u*u - m*v
                gamma = (1-t)*(L-v) - ((1-t)*u)**2/(4*L)
                assert 4*L*gamma == t*(1-t)*gate
                assert (gamma >= 0) == (gate >= 0)
                assert (2*m*u*u)*(L/2-v*(1-v/m)) == m*L*(2*L-3*v)**2+2*v*v*gate
                if u>0 and gate>=0:
                    assert v*(1-v/m)<=L/2
                checks+=1
        v = 2*L/3
        m = 8*L/3
        assert (2*L-v)**2 == m*v and v*(1-v/m)==L/2
    print("Exact interior scalar/gain cases:", checks, "; continuum equality checks: 18")


if __name__ == "__main__":
    main()
