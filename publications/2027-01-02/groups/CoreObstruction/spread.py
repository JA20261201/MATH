#!/usr/bin/env python3
"""Finite functional-matrix replay for the stable-lattice spread inequality.

Coefficients of monomial lifts are 1. Lattice generators are obtained
by explicitly relaxing adjusted path costs, not by computing a general
Smith normal form or proving existence of the lattice in general.
"""
import argparse
from collections import Counter
from random import Random
import sys


def need(ok, message):
    if not ok:
        raise ValueError(message)


def power(D, n):
    P = [(i, 0) for i in range(len(D))]
    def compose(A,B):
        return [None if x is None or A[x[0]] is None else
                (A[x[0]][0],x[1]+A[x[0]][1]) for x in B]
    while n:
        if n & 1:
            P=compose(D,P)
        D=compose(D,D)
        n >>= 1
    return P


def lattice(D, q, r):
    # All starting vertices, all lengths <= r-1. Bellman relaxation
    # retains the minimum over paths of length <= last iteration.
    a = [0]*len(D)
    for _ in range(r-1):
        b = a[:]
        for i, x in enumerate(D):
            if x is not None:
                j, e = x
                b[j] = max(b[j], a[i]+q-e)
        if a == b:
            break
        a = b
    return a


def verify(D, q, r, stats, corrupt=False, expected=None):
    m, s, T = len(D), q*r, r-1
    tau = T-(q-1)*m
    need(tau > 0, 'rank range')
    R, X = power(D, r), power(D, T)
    need(all(x is None or x[1] >= s for x in R), 'nilpotence')
    h = m-len({x[0] for x in X if x is not None and x[1] < s})
    need(h > 0, 'no long-power deficit')
    a = lattice(D,q,r)
    if corrupt:
        # Ignore genuine saturation and use the original lattice instead.
        a = [0]*m
    B = [None if x is None else (x[0], x[1]-q+a[x[0]]-a[i])
         for i,x in enumerate(D)]
    need(all(x is None or x[1] >= 0 for x in B), 'lattice is not S-stable')
    need(all(x is None or x[1] >= 1 for x in power(B,m)), 'lattice is not contractive')
    # Test independent closed path expression for small graphs.
    if m <= 25:
        direct = [0]*m
        for i in range(m):
            v, cost = i, 0
            for _ in range(T):
                if D[v] is None:
                    break
                v,e = D[v]
                cost += e-q
                direct[v] = max(direct[v], -cost)
        need(a == direct, 'path lattice mismatch')
    b = sorted(a)
    for j in range(1, (m-1)//h+1):
        gap = j*tau//m
        for i in range(m-j*h):
            need(b[i+j*h] >= b[i]+gap, 'ordered spread')
            stats['comparisons'] += 1
            stats['positive comparisons'] += gap > 0
    if expected is not None:
        need(h == expected, 'shift deficit')
        # Explicit constant: potential oscillation <= 4*m0/W+3 (q=3, a=4);
        # unit tree column can enlarge a path deficit by at most q.
        need(sum(a)*h <= 16*r*r, 'shift lattice index scaling')
        stats['scaling'] += 1
        stats['minimum scaled h'] = min(stats.get('minimum scaled h',h),h)
        stats['maximum scaled h'] = max(stats['maximum scaled h'],h)
    stats.update(dict(total=1, nontrivial=h<m, nonzeroL=any(a),
                      zero=None in D,
                      collisions=(len({x[0] for x in D if x}) <
                                  sum(x is not None for x in D))))


def shift(q,r,a,b,m,W,L):
    scale,slope = W*b,(a-2*b)*m+W
    inv = pow(b,-1,m)
    def U(j):
        v = -(slope*j//scale)
        return v+(-j*inv-v)%m
    def index(j):
        return j if j >= 0 else m+L+j
    D=[]
    for j in list(range(m))+list(range(-L,0)):
        k=j+b if j+b<0 else (j+b)%m
        e, rem = divmod(1+U(k)-U(j),m)
        need(rem == 0,'rounded potential')
        D.append((index(k),q+e))
    return D+[(j+b,0) for j in range(m-W,m-b)]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control',action='store_true')
    stats=Counter()
    if parser.parse_args().negative_control:
        verify([(1,2),(0,5)],3,9,stats,True)
        raise RuntimeError('negative control unexpectedly passed')
    rng=Random(34001)
    for q,r in [(3,27),(4,32),(5,125),(3,81)]:
        for _ in range(600):
            m=rng.randint(1,min(25,(r-2)//(q-1)))
            D=[None if rng.randrange(10)==0 else
               (rng.randrange(m),rng.choice([0,q-1,q,q+1,2*q,4*q,r*q-1]))
               for i in range(m)]
            if not all(x is None or x[1]>=q*r for x in power(D,r)):
                continue
            # Restrict to examples with strictly positive adjusted cycles.
            B=[None if x is None else (x[0],x[1]-q) for x in D]
            good=True
            for i in range(m):
                seen={}
                v,c=i,0
                while v not in seen and B[v] is not None:
                    seen[v]=c
                    v,e=B[v]
                    c+=e
                if v in seen and c-seen[v]<=0:
                    good=False
                    break
            if good:
                verify(D,q,r,stats)
    for q,r,a,b,m,W,L in [(3,243,9,2,53,7,2),
                           (3,729,15,3,145,9,5),
                           (4,512,19,2,53,15,15)]:
        verify(shift(q,r,a,b,m,W,L),q,r,stats)
    q,a=3,4
    for r in (243,729,2187):
        T=r-1
        for W in range(2*a+(T-2*a)%a, max(2*a+1,r//18),a):
            m=(T-W)//a
            if m>W+1 and (a-2)*m>(2*q+5)*W and 2*(m+2*W-1)<T:
                verify(shift(q,r,a,1,m,W,W),q,r,stats,expected=2*W-1)
    for key in ('nontrivial','positive comparisons','nonzeroL','zero','collisions','scaling'):
        need(stats[key]>0,'missing coverage: '+key)
    print('PASS: functional stable lattice and ordered spreads')
    print('; '.join(f'{k}={stats[k]}' for k in sorted(stats)))


if __name__=='__main__':
    try:
        main()
    except ValueError as exc:
        print('FAIL:',exc,file=sys.stderr)
        sys.exit(1)
