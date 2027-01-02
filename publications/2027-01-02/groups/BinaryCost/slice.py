#!/usr/bin/env python3
"""Exhaustive small F2 alternating diagrams for the exact-rank Jordan slice.

Uses explicit sets of all vectors, not matrix elimination. Relations D and G
are respectively B x A and A x B, encoded by x+2**w*y. The canonical maps
cover all pairs with zero composites of prescribed ranks up to basis changes.
Finite controls are not proofs for arbitrary dimension or fields.
"""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
import random
import sys

INF = 99


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def dim(S):
    n = len(S)
    require(n > 0 and n & (n-1) == 0, "not a subspace")
    return n.bit_length()-1


def span(S):
    V = {0}
    for v in S:
        if v not in V:
            V |= {x ^ v for x in V}
    return frozenset(V)


def subspaces(n):
    seen = {frozenset({0})}
    layer = seen.copy()
    for _ in range(n):
        next_layer = set()
        for V in layer:
            for v in range(1, 1 << n):
                if v not in V:
                    next_layer.add(V | frozenset(x ^ v for x in V))
        layer = next_layer - seen
        seen |= layer
    return sorted(seen, key=lambda S: (len(S), sorted(S)))


def relation(w, edges):
    return span(x | (y << w) for x, y in edges)


def extract(w, pmap, qmap, D, G):
    mask = (1 << w)-1
    # Transport edges and composites.
    if any((qmap[v & mask] | (pmap[v >> w] << w)) not in G for v in D):
        return None
    if any((pmap[v & mask] | (qmap[v >> w] << w)) not in D for v in G):
        return None
    domD = {v & mask for v in D}
    domG = {v & mask for v in G}
    O = {v >> w for v in G if not v & mask} & domD
    E = {v >> w for v in D if not v & mask} & domG
    # All alternating paths to zero, terminating in D.
    def pre(R, V):
        return {v & mask for v in R if v >> w in V}

    H = {0}
    Fs, Gs = [], []
    for i in range(2*w+8):
        H = pre(D if i % 2 == 0 else G, H)
        (Fs if i % 2 == 0 else Gs).append(H & (O if i % 2 == 0 else E))
    require(Fs[-1] == Fs[-2] and Gs[-1] == Gs[-2], "unstable death flags")
    require(all(X <= Y for L in (Fs, Gs) for X,Y in zip(L,L[1:])),
            "nonmonotone death flags")
    # Indices 0 through w+1 then infinity suffice by termination.
    lim = w+2
    F = Fs[:lim] + [O]
    K = Gs[:lim] + [E]
    labels = list(range(lim)) + [INF]
    require(len(F) == len(K) and F[-2] == Fs[-1] and K[-2] == Gs[-1],
            "death flags exceed index range")

    def plus(X,Y):
        return {x ^ y for x in X for y in Y}

    A = [plus({qmap[x] for x in V}, K[0]) for V in F]
    B = [plus({pmap[x] for x in V}, F[1]) for V in K]
    require(A[-1] <= E and B[-1] <= O, "cup leaves start space")
    require(A[0] == K[0] and B[0] == F[1], "cup does not respect zero quotient")
    R = [[dim(X & Y)-dim(K[0]) for Y in K] for X in A]
    S = [[dim(X & Y)-dim(F[1]) if j else 0
          for j,Y in enumerate(F)] for X in B]
    require(all(row[1] == 0 for row in S), "backward endpoint")

    odd = Counter({labels[i]:dim(F[i])-dim(F[i-1]) for i in range(1,len(F))})
    even = Counter({labels[i]:dim(K[i])-dim(K[i-1]) for i in range(1,len(K))})
    blocks = Counter()

    def delta(M,i,j):
        return M[i][j]-M[i-1][j]-M[i][j-1]+M[i-1][j-1]

    for i,ell in enumerate(labels[1:],1):
        for j,h in enumerate(labels[1:],1):
            f,b = delta(R,i,j),delta(S,j,i)
            require(f >= 0 and b >= 0, "negative pair count")
            require(not f or h <= ell, "invalid forward pair")
            require(not b or 2 <= ell <= h+1, "invalid backward pair")
            blocks['a',ell,h] += f
            blocks['b',ell,h] += b
            odd[ell] -= f+b
            even[h] -= f+b
    require(min(list(odd.values())+list(even.values())) >= 0,
            "negative isolated count")
    for ell,num in odd.items():
        blocks['O',ell,0] += num
    for h,num in even.items():
        blocks['E',0,h] += num
    return tuple(sorted(blocks.elements()))


def parameters(blocks):
    a=b=m=F=F_inf=t=0
    for kind,ell,h in blocks:
        a += (1 if ell==INF else ell)+(1 if h==INF else (h+1 if h else 0))
        b += (1 if ell==INF else ell)+(1 if h==INF else h)
        if kind == 'O' and ell==INF:
            t += 1
        if kind == 'a':
            F += 1
            F_inf += ell==INF
            m += 1 if ell==INF else h+1
            b += ell==h<INF
        if kind == 'b':
            m += 1 if h==INF else ell
            b += ell==h+1<INF
    return a,b,m,m-F+F_inf,t


def allowed(w,p,z,blocks,negative=False):
    a,b,m,p0,t = parameters(blocks)
    return (z==m and w>=max(a,b) and p>=p0
            and 2*w-p>=a+b-p0-(0 if negative else t))


def candidates(w):
    lengths = list(range(1,w+1))+[INF]
    opts = [('O',ell,0) for ell in lengths] + [('E',0,h) for h in lengths]
    opts += [('a',ell,h) for ell in lengths for h in lengths if h<=ell]
    opts += [('b',ell,h) for ell in lengths for h in lengths if 2<=ell<=h+1]
    opts = sorted(opts)
    opts = [o for o in opts if max(parameters((o,))[:2])<=w]
    return {bs for k in range(w+1) for bs in combinations_with_replacement(opts,k)
            if max(parameters(bs)[:2])<=w}


def exhaustive(w,negative=False):
    spaces = subspaces(2*w)
    possible = candidates(w)
    exact = total = slices = 0
    for p in range(w+1):
        for z in range(w-p+1):
            slices += 1
            pi = [x & ((1<<p)-1) for x in range(1<<w)]
            q = [x & (((1<<z)-1)<<p) for x in range(1<<w)]
            observed = set()
            for D in spaces:
                for G in spaces:
                    bs = extract(w,pi,q,D,G)
                    if bs is None:
                        continue
                    total += 1
                    if parameters(bs)[2] != z:
                        continue
                    exact += 1
                    observed.add(bs)
            predicted = {bs for bs in possible if allowed(w,p,z,bs,negative)}
            require(observed == predicted,
                    f"slice mismatch w={w} P={p} z={z}")
    print(f"PASS w={w}: {len(spaces)} subspaces, {slices} slices, "
          f"{total} compatible diagrams, {exact} exact-z diagrams")


def chosen():
    # w=3, two isolated finite odd strings of lengths 2 and 1.
    # Coordinates: A2,A4,a2, and B1,B3,b1.
    w=3
    D=relation(w,[(1,1),(2,2),(4,4)])
    G=relation(w,[(0,1),(1,2),(2,0),(0,4),(4,0)])
    pi=[4 if x&1 else 0 for x in range(8)]
    q=[4 if x&2 else 0 for x in range(8)]
    bs=extract(w,pi,q,D,G)
    require(bs == (('O',1,0),('O',2,0)), "nonminimal-z example mismatch")
    require(parameters(bs)[2]==0 and dim(set(q))==1 and dim(set(pi))==1,
            "nonminimal-z rank mismatch")
    # Deterministic random sampling of arbitrary relations in dimension six.
    rnd=random.Random(332)
    valid=exact=0
    for p in range(w+1):
        for z in range(w-p+1):
            pi=[x&((1<<p)-1) for x in range(8)]
            q=[x&(((1<<z)-1)<<p) for x in range(8)]
            for _ in range(1000):
                D=span(rnd.randrange(64) for _ in range(rnd.randrange(7)))
                G=span(rnd.randrange(64) for _ in range(rnd.randrange(7)))
                bs=extract(w,pi,q,D,G)
                if bs is None:
                    continue
                valid+=1
                if parameters(bs)[2]==z:
                    exact+=1
                    require(allowed(w,p,z,bs),"random slice necessity failed")
    print(f"PASS w=3: 10000 sampled diagrams, {valid} compatible, {exact} exact-z; "
          "two isolated odd strings at z=1>m=0")


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--negative-control',action='store_true')
    args=parser.parse_args()
    try:
        # The negative control wrongly omits the isolated-persistent discount.
        for w in range(1,3):
            exhaustive(w,args.negative_control)
        chosen()
    except ValueError as err:
        print("FAIL: "+str(err),file=sys.stderr)
        return 1
    return 0


if __name__=='__main__':
    sys.exit(main())
