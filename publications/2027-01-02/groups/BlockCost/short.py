#!/usr/bin/env python3
"""Finite controls for short-block examples, via direct tensor cocycles.
No external dependencies; run python3 -I -B short.py.
--negative-control deliberately changes a defining N arrow and must fail.
"""
from pathlib import Path
import argparse
import itertools
import runpy
import sys

globals().update({k:v for k,v in runpy.run_path(
    str(Path(__file__).with_name('check.py'))).items()
    if k in ('check','basis','mul','power','direct','exhaustive','samples','relation','check_jordan')})


def module(r,s,negative=False):
    h = r+1 if r>=3 else 4
    n = h*s+1
    N,T = [{} for _ in range(n)],[{} for _ in range(n)]
    for i in range(h):
        for j in range(s-1):
            T[i*s+j]={i*s+j+1:1}
    # T-linear extension of the prescribed N-arrows on the heads.
    def arrow(i,j,d):
        for k in range(s-d):
            N[(i-1)*s+k] = {(j-1)*s+d+k:1}
    if r>=3:
        for i in range(1,r-1):
            arrow(i,i+1,0)
        arrow(r-1,r,1)
        arrow(r,r+1,s-1)
    else:
        arrow(1,2,1)
        arrow(2,3,s-1)
        arrow(3,4,2)
    N[-1] = {} if negative else {s-1:1}
    return tuple(N),tuple(T)


def test(p,r,s,negative=False):
    N,T=module(r,s,negative)
    check_jordan(p,T,[s]*(r+1 if r>=3 else 4)+[1])
    X,Y=power(p,N,r-1),power(p,T,s-1)
    check(not any(mul(p,N,X)) and not any(mul(p,T,Y)) and mul(p,N,T)==mul(p,T,N),
          'invalid commuting module')
    D = direct(p,N,X,T,Y,5)
    expected=([2]+[0]*5 if r>=3 else [2,1]+[0]*4)
    check(D == expected,'short example odd profile {} != {} at p={},r={},s={}'.format(D,expected,p,r,s))
    if r==2:
        check(direct(p,N,X,T,Y,5,degrees=range(1,12))==[2,2,1]+[0]*8,
              'wrong full profile in square-zero N family')
    print('p={},r={},s={},n={}: {}'.format(p,r,s,len(N),D))


def all_full(p,r,s,h):
    # Enumerate T-linear N for fixed T consisting of h full blocks.
    n=s*h
    T=tuple({i+1:1} if i%s != s-1 else {} for i in range(n))
    for coeff in itertools.product(range(p), repeat=h*n):
        N=tuple({i+k:a for i,a in enumerate(coeff[j*n:(j+1)*n])
                 if a and i%s+k<s} for j in range(h) for k in range(s))
        if not any(power(p,N,r)):
            yield N,T


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control',action='store_true')
    opts=parser.parse_args()
    if opts.negative_control:
        test(3,3,3,True)
        return 2
    for p,r,s in [(2,4,2),(2,4,4),(2,8,2),(2,8,4),(3,3,3),(3,3,9),(3,9,3),
                  (5,5,5),(2,2,4),(2,2,8)]:
        test(p,r,s)
    # All nilpotent commuting N,T of the indicated dimension with only
    # full-size T-blocks. Include all matrices, not only triangular ones.
    count=0
    for p,n,r,s in [(2,2,2,2),(2,2,4,2),(2,3,2,2),(3,2,3,3)]:
        found=0
        for N,T in exhaustive(p,n,r,s):
            Y=power(p,T,s-1)
            if s*len(basis(p,Y))!=n:
                continue
            X=power(p,N,r-1)
            D=direct(p,N,X,T,Y,4)
            check(len(set(D))==1,'nonconstant all-full T odd profile {}'.format(D))
            found+=1
        count+=found
        print('all-full samples p={},n={},r={},s={}: {}'.format(p,n,r,s,found))
    fixed_count=0
    for p,r,s,h in [(2,2,2,2),(2,4,2,2),(2,2,4,1),(3,3,3,1),
                      (2,2,4,2)]:
        found=0
        for N,T in all_full(p,r,s,h):
            X,Y=power(p,N,r-1),power(p,T,s-1)
            check(mul(p,N,T)==mul(p,T,N),'centralizer enumeration error')
            D=direct(p,N,X,T,Y,3)
            check(len(set(D))==1,'nonconstant all-full profile {}'.format(D))
            found+=1
        fixed_count+=found
        print('fixed all-full T p={},r={},s={},h={}: {}'.format(p,r,s,h,found))
    print('fixed full-block centralizer pairs: {}'.format(fixed_count))
    check(count>0 and fixed_count>0,'no all-full T modules tested')
    print('PASS: 10 sharp constructions, {} exhaustive all-full T pairs'.format(count))
    return 0

if __name__=='__main__':
    try:
        sys.exit(main())
    except ValueError as error:
        print('FAIL:',error,file=sys.stderr)
        sys.exit(1)
