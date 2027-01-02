#!/usr/bin/env python3
"""Finite checks for the asymmetric binary case s=2<r.

Requires only Python 3.8+ and the companion check.py in this directory.
All arithmetic is over F_2. Independent alternating-relation and signed
total-complex computations are compared; examples are not general proofs.
--negative-control deliberately omits the degree-two terminal equation.
"""
import argparse
import itertools
import random
import runpy
import sys
from pathlib import Path

globals().update({k: v for k, v in
                  runpy.run_path(str(Path(__file__).with_name('check.py'))).items()
                  if not k.startswith('_') and callable(v)})


def construct(r, do, od, de, ed, pad):
    N, T = [], []

    def node():
        N.append({})
        T.append({})
        return len(N)-1

    def chain():
        v = [node() for _ in range(r)]
        for i, j in zip(v, v[1:]):
            N[i] = unit(j)
        return v[0], v[-1]

    for _ in range(pad):
        v, y = node(), node()
        T[v] = unit(y)
    for _ in range(do):
        v, y = node(), node()
        N[v] = T[v] = unit(y)
    for l in od:
        u = node()
        for _ in range(l):
            v, y = chain()
            a, w = node(), node()
            N[a] = T[u] = unit(w)
            T[a] = unit(y)
            u = v
    for _ in range(de):
        v, w = chain()
        u, y = node(), node()
        T[u], T[v] = unit(w), unit(y)
    for l in ed:
        u = node()
        for _ in range(l):
            v, w = chain()
            T[u] = unit(w)
            u, y = node(), node()
            T[v] = N[u] = unit(y)
        v, w = chain()
        T[u] = unit(w)
    return tuple(N), tuple(T)


def relation_on_U(A, T, U):
    # x=Av is required to lie in U, whereas y=Tv already does.
    n = len(A)
    vv = first(2, ker(2, A+U), n)
    return basis(2, ({**apply(2,A,v), **shift(apply(2,T,v),n)} for v in vv))


def alternating(N, X, T, last):
    n = len(N)
    U = basis(2,T)
    D, G = [relation_on_U(A,T,U) for A in (N,X)]

    def intersect(A,B):
        return basis(2, mul(2,A,first(2,ker(2,A+B),len(A))))

    def preimage(P,H):
        left = tuple(block(v,0,n) for v in P)
        right = tuple(block(v,n,2*n) for v in P)
        return basis(2,mul(2,left,first(2,ker(2,right+H),len(P))))

    starts = [intersect(mul(2,T,ker(2,N)),X),
              intersect(mul(2,T,ker(2,X)),N)]
    H, seq = (), [[], []]
    # Backwards: the terminal step is always D (horizontal degree 0).
    for m in range(1,2*last+1):
        H = preimage(D if m % 2 else G,H)
        B = starts[m % 2]
        seq[m % 2].append(len(basis(2,B+H))-len(H))
    return seq[1], seq[0]


def verify_binary(r,N,T,expected=None,negative=False):
    X=power(2,N,r-1)
    check(not any(mul(2,N,X)) and not any(mul(2,T,T))
          and mul(2,N,T)==mul(2,T,N),'bad module')
    f=len(basis(2,T))
    last=max(3,f+2)
    odd,even=alternating(N,X,T,last)
    check(odd[-1]==odd[-2] and even[-1]==even[-2],'profile not stable')
    check(all(a>=b for seq in (odd,even) for a,b in zip(seq,seq[1:])),
          'nonmonotonic profile')
    do,de=odd[-1],even[-1]
    o,e=(sum(v-vs[-1] for v in vs)+vs[-1] for vs in (odd,even))
    cost=2*o-do+2*e+even[0]-de
    check(f>=cost,'joint lower bound violated: f={} cost={} profiles={},{}'
          .format(f,cost,odd,even))
    if expected is not None:
        do,od,de,ed,pad=expected
        check(odd==[do+sum(l>j for l in od) for j in range(last)],
              'odd construction profile mismatch')
        check(even==[de+sum(l>j for l in ed) for j in range(last)],
              'even construction profile mismatch')
        check(f==cost+pad,'construction cost mismatch')
    # Compare checks all degrees through stabilization; truncate the long
    # repeated tail beforehand to avoid quadratic work in module rank.
    def trim(v):
        j=len(v)-1
        while j and v[j]==v[j-1]:
            j-=1
        return v[:j+1]
    return compare(2,N,X,T,T,trim(odd),trim(even),negative)


def exhaustive_binary():
    n=3
    nil=[]
    for entries in itertools.product(range(2),repeat=n*n):
        A=tuple({i:a for i,a in enumerate(entries[j:j+n]) if a}
                for j in range(0,n*n,n))
        if not any(power(2,A,n)):
            nil.append(A)
    for N,T in itertools.product(nil,repeat=2):
        if not any(mul(2,T,T)) and mul(2,N,T)==mul(2,T,N):
            yield N,T


def samples_binary(r):
    # Random commuting maps on filtered *N*-strings, enabling nonzero X.
    rng=random.Random(329+r)
    for k in range(50):
        lengths=[r]+[rng.randint(1,r) for _ in range(3)]
        starts=[sum(lengths[:i]) for i in range(4)]
        N,T=[{} for _ in range(sum(lengths))],[{} for _ in range(sum(lengths))]
        for i,(a,m) in enumerate(zip(starts,lengths)):
            for t in range(m-1):
                N[a+t]=unit(a+t+1)
            if i>=2:
                continue
            for b,h in zip(starts[2:],lengths[2:]):
                for d in range(max(h-m,0),h):
                    if rng.randrange(2):
                        for t in range(h-d):
                            T[a+t][b+d+t]=1
        yield tuple(N),tuple(T)


def filtered_T(r):
    # A separate family: arbitrary upper-filtration maps N commuting with
    # T, with r filtration layers and T-string lengths one or two.
    rng=random.Random(59230+r)
    for k in range(40):
        lengths=[2]*r if k==0 else [rng.randint(1,2) for _ in range(r)]
        starts=[sum(lengths[:i]) for i in range(r)]
        N,T=[{} for _ in range(sum(lengths))],[{} for _ in range(sum(lengths))]
        for i,(a,m) in enumerate(zip(starts,lengths)):
            if m==2:
                T[a]=unit(a+1)
            for b,h in zip(starts[i+1:],lengths[i+1:]):
                for d in range(max(h-m,0),h):
                    if rng.randrange(2):
                        for t in range(h-d):
                            N[a+t][b+d+t]=1
        yield tuple(N),tuple(T)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control',action='store_true')
    if parser.parse_args().negative_control:
        data=(0,[],0,[1],0)
        verify_binary(4,*construct(4,*data),data,True)
        print('ERROR: missing terminal equation undetected',file=sys.stderr)
        return 2
    count=rounds=0
    for N,T in exhaustive_binary():
        rounds+=verify_binary(4,N,T)
        count+=1
    print('exhaustive dimension 3:',count,'modules')
    nc=0
    for r in (4,8):
        for N,T in itertools.chain(samples_binary(r),filtered_T(r)):
            rounds+=verify_binary(r,N,T)
            count+=1
        for data in [(0,[],0,[],0),(1,[],0,[],0),(0,[1],0,[],0),
                     (0,[3],0,[],0),(0,[],1,[],0),(0,[],0,[1],0),
                     (0,[],0,[3],0),(2,[1,2],3,[1,2,3],2)]:
            rounds+=verify_binary(r,*construct(r,*data),data)
            count+=1
            nc+=1
    print('constructions:',nc)
    print('PASS: {} modules; {} odd and {} even degree comparisons'
          .format(count,rounds,rounds))
    return 0


if __name__=='__main__':
    try:
        sys.exit(main())
    except ValueError as error:
        print('FAIL:',error,file=sys.stderr)
        sys.exit(1)
