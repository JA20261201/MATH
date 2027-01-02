#!/usr/bin/env python3
"""Finite arithmetic checks of the two-layer positive CRT packing.

The checks reuse the integer realization parameter test in packing.py.
They do not construct coefficient matrices or prove asymptotic estimates.
"""
import argparse
from functools import lru_cache
from math import isqrt, lcm, prod
from pathlib import Path
import runpy
import sys

base = runpy.run_path(str(Path(__file__).resolve().with_name('packing.py')))
check, ceildiv, denominators, binary = (base[k] for k in ('check','ceildiv','denominators','binary'))


@lru_cache(None)
def setup(n):
    ds = tuple(d for d in range(n+1,2*n+1)
               if all(d%i for i in range(2,isqrt(d)+1)))
    P = prod(ds)
    h,C = 1,1
    while C < 2*n:
        h += 1
        C = lcm(C,h)
    check(C <= 2*n*h and h < n, 'small denominator size')
    C0, cs = denominators(h)
    check(C == C0, 'small denominator factorization')
    return P,tuple((d,P//d,pow(P//d,-1,d)) for d in ds),h,C,cs


def append_binary(blocks,a,x):
    check(x >= 0, 'negative numerator')
    while x:
        b = x & -x
        blocks.append((a,b))
        x -= b


def nested(r,q,g,corrupt=False):
    T = r-1
    n = 2*T.bit_length()+2
    P,ds,h,C,cs = setup(n)
    M = 16*n*h*h
    B = ceildiv(32*h*T,g)
    check(P>=r and M<=g and 16*g<=T, 'nested range')
    check(T>=100*(q+1)*(2*B*n*h)**2,'nested size condition')
    N = ceildiv((g+M)*B*C*P,T)
    blocks = []
    rem = N
    for d,u,inv in ds:
        y=(N*inv-h*C)%d
        v=h*C+y
        rem-=v*u
        s=v
        for c,f,inv0 in cs:
            x=(v*inv0)%c
            s-=x*f
            append_binary(blocks,B*d*c,x)
        z, residue=divmod(s,C)
        check(residue==0 and 1<=z<=h,'small CRT decomposition')
        append_binary(blocks,B*d,z)
    R,residue=divmod(rem,P)
    check(residue==0 and 0<=R<=67*h*C,'large CRT decomposition')
    append_binary(blocks,B*C,R)
    if corrupt:
        blocks.pop()
    num=sum(b*(B*C*P//a) for a,b in blocks)
    check(num==N,'nested numerator mismatch')
    check((g+M)*B*C*P <= T*num < (g+M+1)*B*C*P,'nested rounding')
    check(len(blocks)<=4*n*h*h,'nested block count')
    out=H=0
    uncut=[]
    for a,b in blocks:
        m,k=binary(T,q,a,b,0)
        out+=m
        H+=k
        uncut.append((a,b,m,k))
    gap=out-g
    weight=sum(a for a,b in blocks)
    check(0<=gap<=M<=weight,'nested cut capacity')
    result=0
    for a,b,m,k in uncut:
        cut=min(gap,a)
        gap-=cut
        m1,k1=binary(T,q,a,b,cut)
        check(m1==m-cut and k1==k,'nested exact cut')
        result+=m1
    check(result==g and gap==0 and H<8*weight,'nested assembled output')
    return len(blocks),weight


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control',action='store_true')
    if parser.parse_args().negative_control:
        nested(2**128,4,2**123,True)
        raise RuntimeError('negative control passed')
    cases=blocks=0
    for p,e in ((2,2),(2,4),(3,1),(3,2),(5,1),(7,1)):
        q=p**e
        for j in (48,64,90,128,170,256,384,512):
            r=p**j
            T=r-1
            n=2*T.bit_length()+2
            P,ds,h,C,cs=setup(n)
            # First eligible g under the explicit size hypotheses.
            maxB=isqrt(T//(100*(q+1)))//(2*n*h)
            if maxB<=0 or P<r:
                continue
            lower=max(16*n*h*h,ceildiv(32*h*T,maxB))
            targets={lower,lower+1,2*lower,T//16,T//16-1,T//17,T//31,T//(4*q+1),isqrt(lower*(T//16))}
            for g in sorted(x for x in targets if lower<=x<=T//16):
                count,_=nested(r,q,g)
                cases+=1
                blocks+=count
    check(cases>0 and blocks>0,'empty coverage')
    print('PASS: nested packings',cases,'blocks',blocks)

if __name__=='__main__':
    try:
        main()
    except ValueError as exc:
        print('FAIL:',exc,file=sys.stderr)
        sys.exit(1)
