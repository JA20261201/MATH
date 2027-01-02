#!/usr/bin/env python3
"""Exact tests of positive rational packing and the single-block regime.

All computations concern integer parameters of the shifted-cycle theorem.
This does not form the large coefficient matrices or prove growth estimates.
"""
import argparse
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
import sys


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def ceildiv(n, d):
    return (n+d-1)//d


def cubert(n):
    lo, hi = 0, 1 << ceildiv(n.bit_length(), 3)
    while hi-lo > 1:
        x = (hi+lo)//2
        if x**3 > n:
            hi = x
        else:
            lo = x
    return lo


@lru_cache(None)
def denominators(n):
    # Maximal prime powers, checked against a separate lcm calculation.
    ds = []
    for p in range(2, n+1):
        if any(p%i == 0 for i in range(2, isqrt(p)+1)):
            continue
        d = p
        while d*p <= n:
            d *= p
        ds.append(d)
    P = prod(ds)
    check(P == lcm(*range(1,n+1)), 'wrong denominator product')
    return P, tuple((d, P//d, pow(P//d,-1,d)) for d in ds)


def shifted(T, q, a, b, m, cut):
    W = T*b-a*m
    L = W-cut
    check(a >= q >= 3 and gcd(m,b) == 1 and b > 0, 'shift parameters')
    check(1 <= a-2*b <= W and m > W+b, 'shift separation')
    check((a-2*b)*m > (2*q+5)*W*b, 'weight gap')
    check(min(W,b) <= L <= W, 'parallel path length')
    g = m-W+L
    f = m+L+max(W-b,0)
    H = f-g
    check(g > 0 and H == 2*W-min(W,b), 'rank accounting')
    return g, H


def binary(T, q, a, b, cut):
    check(b > 0 and b & (b-1) == 0, 'not binary')
    check(a >= max(q,4*b) and T >= 100*(q+1)*a*a, 'binary size')
    check(0 <= cut <= a, 'cut too large')
    m = T*b//a-2
    m -= 1-m%2
    check(2*a <= T*b-a*m < 4*a, 'odd rounding')
    out, H = shifted(T,q,a,b,m,cut)
    check(out == m-cut and H < 8*a, 'binary output')
    return out, H


def pack(r, q, g, corrupt=False):
    T = r-1
    n = 2*T.bit_length()+2
    B = ceildiv(32*n*T,g)
    M = 512*n*n
    check(n >= q and M <= g and 8*g <= T, 'dense range')
    check(T >= 100*(q+1)*(B*n)**2, 'dense cutoff')
    P, ds = denominators(n)
    check(P >= r, 'lcm too small')
    N = ceildiv((g+M)*B*P,T)
    blocks = []
    rem = N
    for d, u, inv in ds:
        x = (N*inv)%d
        check((N-u*x)%d == 0, 'rational residue')
        rem -= u*x
        # Repeatedly peel the least binary digit present.
        while x:
            b = x & -x
            blocks.append((B*d,b))
            x -= b
    A, residue = divmod(rem,P)
    check(residue == 0 and 31*n <= A <= 67*n, 'plain multiplicity')
    if corrupt:
        A -= 1
    # Verify numerator directly from all selected fractions, over BP.
    numerator = A*P + sum(b*(B*P//a) for a,b in blocks)
    check(numerator == N, 'plain block omitted from numerator')
    check((g+M)*B*P <= T*numerator < (g+M+1)*B*P, 'rounding')
    count = A+len(blocks)
    check(count <= 68*n*n, 'too many blocks')
    # Compress repeated copies of the same block. We need only the full
    # cut, one partial cut, and no cut for the repeated plain portion.
    m0, h0 = binary(T,q,B,1,0)
    out = A*m0
    H = A*h0
    for a,b in blocks:
        size, h = binary(T,q,a,b,0)
        out += size
        H += h
    check(2*count*B*P <= T*N-out*B*P < 4*count*B*P, 'total odd rounding')
    gap = out-g
    check(0 <= gap <= M < A*B, 'insufficient plain capacity')
    full, last = divmod(gap,B)
    u, hu = binary(T,q,B,1,B)
    v, hv = binary(T,q,B,1,last)
    check(hu == hv == h0, 'excess changed under cutting')
    check(out-A*m0+full*u+v+(A-full-1)*m0 == g, 'assembled output')
    weight = A*B + sum(a for a,b in blocks)
    check(H < 8*weight and weight <= B*(67*n+n*n*n.bit_length()), 'budget')
    return count, len(blocks)


def meso(r, q, g):
    T = r-1
    check(g*g >= 10000*T and g**3 <= T*T, 'mesoscopic range')
    a = T//g-1
    m = T//a-16
    W = T-a*m
    check(16*a <= W < 17*a, 'single-block window')
    out, H = shifted(T,q,a,1,m,m-g)
    check(out == g and H*g < 34*T, 'single-block price')
    check(r <= q*(g+H)*(H+1), 'row obstruction')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        pack(2**128,4,2**124,True)
        raise RuntimeError('corruption passed')
    dense = total = nonplain = middle = 0
    for p,e in ((2,2),(2,4),(3,1),(3,2),(5,1),(7,1)):
        q = p**e
        for j in (48,64,90,128,170,256,384,512):
            r = p**j
            T = r-1
            n = 2*T.bit_length()+2
            # Smallest g meeting the dense size inequality.
            max_B = isqrt(T//(100*(q+1)))//n
            if max_B:
                lower = max(512*n*n,ceildiv(32*n*T,max_B))
                choices = {lower,lower+1,2*lower,T//8,T//8-1,
                           T//9,T//17,T//(2*q+1),cubert(T*T),isqrt(T**3)}
                for g in sorted(x for x in choices if lower <= x <= T//8):
                    count, extra = pack(r,q,g)
                    dense += 1
                    total += count
                    nonplain += extra
            left, right = isqrt(10000*T-1)+1, cubert(T*T)
            samples = {left,left+1,right,right-1,(left+right)//2,isqrt(left*right)}
            for g in sorted(x for x in samples if left <= x <= right):
                meso(r,q,g)
                middle += 1
    check(min(dense,middle,nonplain) > 0, 'empty coverage')
    print('PASS: dense packings',dense,'blocks',total,'nonplain',nonplain)
    print('PASS: mesoscopic single blocks',middle)


if __name__ == '__main__':
    try:
        main()
    except ValueError as exc:
        print('FAIL:',exc,file=sys.stderr)
        sys.exit(1)
