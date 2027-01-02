#!/usr/bin/env python3
"""Exact finite integer assembly for the digit-block price bound.

This checks combinatorial allocation, not asymptotic measure claims or
price of the residual block (which uses SharedCycles). Each selected
block uses the periodic variant of the larger-ratio construction.
"""
import argparse
from fractions import Fraction
import sys


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digits(p, e, j, v):
    q = p**e
    check(0 <= v < p**j, 'coefficient range')
    result = []
    for i in range(j, e, -1):
        v, d = divmod(v, p)
        result.extend([p**i]*d)
    check(v < q, 'top digit')
    result.extend([q]*v)
    return result


def sum_blocks(r, q, sizes, losses):
    check(len(sizes) == len(losses), 'block lists')
    output = extra = 0
    for a, lost in zip(sizes, losses):
        # m=r/a-1, W=a-1, L=W+1-lost. Output m-W+L=r/a-lost.
        check(r % a == 0 and a >= q, 'periodic divisor')
        m, W = r//a-1, a-1
        check(m >= max(4*q,W+1), 'periodic size')
        check(1 <= lost <= W, f'block loss {lost} outside [1,{W}]')
        output += r//a-lost
        extra += 2*W-1
    return output, extra


def uniform(p, e, n, g):
    q, r = p**e, p**n
    j = e
    while r >= 4*p**(2*(j+1)):
        j += 1
    A = p**j
    check(r >= 4*A*A and r < 4*(p*A)**2 and 0 <= g < r, 'scale')
    check(r % A == 0, 'division')
    v, rem = divmod(g, r//A)
    sizes = digits(p,e,j,v)
    check(sum(A//a for a in sizes) == v, 'digit identity')
    output, extra = sum_blocks(r,q,sizes,[1]*len(sizes))
    check(0 <= output <= g and g-output == rem+len(sizes), 'remainder')
    # Each digit after e is <=p-1; top is <=q-1. The sum of their
    # associated scales is bounded by p*A+(q-1)*q.
    check(extra <= 2*(p*A+(q-1)*q), 'extra estimate')
    check(g-output < r//A+(q-1)+(p-1)*(j-e)+1, 'remainder estimate')


def dip(p,e,j,D,alpha,corrupt=False):
    q, A, r = p**e, p**j, p**(2*j+D)
    # Prefix ending in digit <=p-2, D+1 copies of p-1, then <=p-2.
    v = alpha*A
    floor = v.numerator//v.denominator
    check(floor % p <= p-2, 'prefix digit')
    fraction = v-floor
    check(1-Fraction(1,p**(D+1)) <= fraction <=
          1-Fraction(1,p**(D+2)), 'repeat window')
    g = (alpha*r).numerator//(alpha*r).denominator
    ceiling = floor+1
    G = ceiling*(r//A)-g
    check(A//p**2 <= G <= A//p, 'gap range')
    sizes = digits(p,e,j,ceiling)
    check(sizes and sizes[0] == A, 'restore last-digit block')
    check(sum(A//a for a in sizes) == ceiling, 'digit identity')
    lost = G-(len(sizes)-1)
    if corrupt:
        lost = A  # one beyond the maximum adjustable loss
    output, extra = sum_blocks(r,q,sizes,[lost]+[1]*(len(sizes)-1))
    check(output == g, 'exact assembly')
    check(extra <= 2*(p*A+(q-1)*q), 'extra estimate')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    args = parser.parse_args()
    if args.negative_control:
        dip(3,1,6,1,Fraction((3**4)*3+1,3**6)+Fraction(8,9*3**6),True)
        raise RuntimeError('negative control unexpectedly passed')
    uniform_count = dip_count = 0
    for p,e in ((2,2),(2,3),(3,1),(3,2),(5,1),(7,1)):
        q = p**e
        for n in range(2*e+3,2*e+13):
            r = p**n
            if r < max(4*q*q, q*(4*q+1)):
                continue
            # Endpoints, aligned multiples, and a fixed rational grid.
            candidates = {0,1,r-1,r//q-1,r//q,r//q+1}
            candidates.update(k*r//257 for k in range(258))
            for g in sorted(candidates-{r}):
                uniform(p,e,n,g)
                uniform_count += 1
        for j in range(max(6,e+4),max(6,e+4)+5):
            A = p**j
            for D in (1,2,5,9,20):
                for numerator in range(1,50):
                    raw = numerator*A//51
                    prefix = raw-(raw%p)+min(raw%p,p-2)
                    # Both endpoint deficits and interior; at the lower
                    # endpoint choose finite trailing zeros, at the other
                    # end an interior rational to avoid ambiguous digits.
                    for factor in (Fraction(1),Fraction(p+1,2*p),Fraction(2*p+1,2*p*p)):
                        frac = 1-factor/p**(D+1)
                        dip(p,e,j,D,(prefix+frac)/A)
                        dip_count += 1
    print('PASS: digit assembly uniform cases', uniform_count, 'dip cases', dip_count)


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        print('FAIL:', error, file=sys.stderr)
        sys.exit(1)
