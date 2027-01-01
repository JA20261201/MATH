#!/usr/bin/env python3
"""Finite exhaustive rank-one local-lattice replay over F_2.
No theorem for arbitrary trees, rank, precision or base field is claimed.
Every module in the specified interval [t^N B,B] is enumerated as a
vector subspace stable under the actual truncated ring multiplication.
Dual windows are Laurent windows; products are tested in the exact ring
modulo the conductor, so reflexivity is not an assumed filter.

The quotient-vector BFS is exhaustive for modules in the displayed
finite interval: row-reduced bases give unique representatives of
the quotient by each enumerated module, and adjoining a cyclic
R-submodule reaches every larger stable subspace. The finite
semigroup calculation only checks containment of the rank-one
profiles and witnesses each generator individually. Direct sums
then realize sums of witnessed generators in possibly higher rank;
no converse equality for rank-one profiles, classification in
arbitrary rank or infinite-precision theorem follows from this replay.
"""
import argparse
import sys
from functools import lru_cache
from collections import deque

class VerificationError(Exception):
    """An explicit verification failure, also enabled under Python -O."""

def require(condition, message):
    if not condition:
        raise VerificationError(message)

def add(basis, x):
    for b in basis:
        if x & (1 << (b.bit_length()-1)):
            x ^= b
    if not x:
        return basis
    p = 1 << (x.bit_length()-1)
    return tuple(sorted([b ^ x if b & p else b for b in basis] + [x],
                        reverse=True))

def reduce(basis, x):
    for b in basis:
        if x & (1 << (b.bit_length()-1)):
            x ^= b
    return x

def elements(basis):
    out = [0]
    for b in basis:
        out += [a ^ b for a in out]
    return out

def members_bits(basis):
    return sum(1 << x for x in elements(basis))

def iterbits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low

def make_basis(values):
    b = ()
    for x in values:
        b = add(b, x)
    return b

def tree_data(tree):
    clusters = []
    depths = {}
    def walk(node, depth):
        if isinstance(node, int):
            depths[node] = depth
            group = (node,)
        else:
            require(isinstance(node, (tuple, list)) and len(node) > 0,
                    "tree internal nodes must be nonempty sequences")
            group = tuple(i for child in node for i in walk(child, depth+1))
        clusters.append((depth, group))
        return group
    leaves = walk(tree, 0)
    require(bool(leaves) and sorted(leaves) == list(range(len(leaves))),
            "tree leaves must have distinct consecutive labels from zero")
    leaf_depths = tuple(depths[i] for i in range(len(leaves)))
    # The first singleton cluster on a path permits all pure coefficients.
    # Unary nodes leading to a single leaf do not increase its conductor.
    conductor = tuple(max((level+1 for level, group in clusters
                           if len(group)>1 and i in group), default=0)
                      for i in range(len(leaves)))
    return clusters, leaf_depths, conductor

def verify_tree(name, tree, N):
    clusters, leaf_depths, c = tree_data(tree)
    require(isinstance(N, int) and N > 0 and N >= max(c),
            f"{name}: precision must be positive and contain the conductor")
    n = len(c)
    size = n*N
    full = (1 << size)-1
    allvec = (1 << (1 << size))-1
    # Actual conductor: the degree after the last nonsingleton cluster.
    # Test all pure powers below c_i against R and its ideal condition.
    def ring_basis(lo=-N, hi=N):
        out = []
        for d in range(0,hi):
            for level, group in clusters:
                if level == d or (len(group)==1 and level < d and leaf_depths[group[0]]==level):
                    out.append(sum(1 << ((d-lo)*n+i) for i in group))
        return make_basis(out)
    rb = ring_basis(0,N)
    exact_rb = ring_basis(-N,N)
    for i, ci in enumerate(c):
        for d in range(ci):
            # Some multiple of pure t^d not in R (possibly t^d itself).
            require(any(reduce(exact_rb,1 << ((e+N)*n+i)) != 0
                        for e in range(d,ci)),
                    f"{name}: conductor too large on branch {i} at degree {d}")
        require(ci == N or reduce(rb,1 << (ci*n+i)) == 0,
                f"{name}: conductor generator absent on branch {i}")
    # Coordinate order is degree-major d*n+i in B/t^N B.
    def multiply_ring(v, g):
        ans = 0
        for p in iterbits(v):
            i,d = p%n,p//n
            for q in iterbits(g):
                j,e = q%n,q//n
                if i==j and d+e < N:
                    ans ^= 1 << ((d+e)*n+i)
        return ans
    # Check full ring is closed under products and contains 1,t.
    require(reduce(rb, (1<<n)-1)==0, f"{name}: truncated ring lacks 1")
    require(N==1 or reduce(rb, ((1<<n)-1)<<n)==0,
            f"{name}: truncated ring lacks common t")
    require(all(reduce(rb,multiply_ring(a,b))==0 for a in rb for b in rb),
            f"{name}: truncated ring not closed under multiplication")
    orbit = [make_basis(multiply_ring(v,g) for g in rb) for v in range(1<<size)]
    # Enumerate every R-stable subspace: start at zero and append cyclic Rv.
    seen = {()}
    todo = deque([()])
    while todo:
        b = todo.popleft()
        pivots = sum(1 << (x.bit_length()-1) for x in b)
        # One representative of each nonzero quotient vector.
        free = full ^ pivots
        x = free
        while x:
            nb = b
            for u in orbit[x]:
                nb = add(nb,u)
            if nb not in seen:
                seen.add(nb)
                todo.append(nb)
            x = (x-1)&free
    # Independent check of each enumerated R-module.
    require(all(reduce(b,multiply_ring(u,g))==0 for b in seen for u in b for g in rb),
            f"{name}: BFS produced a non-module")
    # Colon pairing: M in [t^N B,B]; D=(R:M) in
    # [prod t^{c_i} B_i, prod t^{c_i-N} B_i].
    # Position e*n+i of D is the Laurent exponent c_i-N+e.
    # Pair products outside the conductor can lie between -N and N-1.
    pair_unit = [[0]*size for _ in range(size)]
    for p in range(size):
        i,d = p%n,p//n
        for q in range(size):
            j,e = q%n,q//n
            exponent = d+c[j]-N+e
            if i==j and exponent<c[i]:
                pair_unit[p][q] = reduce(exact_rb,1 << ((exponent+N)*n+i))
    # Multiplication then reduction modulo the actual R is bilinear.
    # Precompute all M,D vector pairs with product in R by xor linearity.
    @lru_cache(None)
    def row_products(x):
        if not x:
            return (0,)*size
        low=x&-x
        p=low.bit_length()-1
        return tuple(a^b for a,b in zip(pair_unit[p],row_products(x^low)))
    compat = []
    transpose = [0]*(1<<size)
    for x in range(1<<size):
        row = row_products(x)
        products=[0]*(1<<size)
        mask=1
        for y in range(1,1<<size):
            low=y&-y
            products[y]=products[y^low]^row[low.bit_length()-1]
            if products[y]==0:
                mask |= 1<<y
        compat.append(mask)
        for y in iterbits(mask):
            transpose[y] |= 1<<x
    def colon(b,table):
        mask=allvec
        for x in b:
            mask &= table[x]
        dual=make_basis(iterbits(mask))
        require(1<<len(dual)==mask.bit_count(),
                f"{name}: colon compatibility set is not a vector space")
        return dual
    refl = []
    for b in seen:
        dual=colon(b,compat)
        dd=colon(dual,transpose)
        require(all(reduce(dd,x)==0 for x in b),
                f"{name}: colon bidual does not contain the original module")
        if b==dd:
            refl.append(b)
    # Project each branch to F2[t]/t^N; dimension difference is normalized length.
    bmasks=[sum(1<<(d*n+i) for d in range(N)) for i in range(n)]
    project={b:tuple(len(make_basis(x&m for x in b)) for m in bmasks) for b in refl}
    bits={b:members_bits(b) for b in refl}
    obs=set()
    pairs=0
    for p in refl:
        for q in refl:
            if len(p)<=len(q) and bits[p]&~bits[q]==0:
                pairs+=1
                lam=tuple(a-b for a,b in zip(project[q],project[p]))
                obs.add((len(q)-len(p),)+lam)
    # Independent semigroup generated by (d,lambda) for each tree node.
    zero=(0,)*(n+1)
    gen=set()
    for _,group in clusters:
        gen.add((1,)+tuple(int(i in group) for i in range(n)))
        if len(group)>1:
            gen.add((len(group)-1,)+(0,)*n)
    semi={zero}
    todo=deque([zero])
    while todo:
        a=todo.popleft()
        for g in gen:
            z=tuple(x+y for x,y in zip(a,g))
            if z[0]<=size and max(z[1:])<=N and z not in semi:
                semi.add(z)
                todo.append(z)
    require(not obs-semi, f"{name}: actual counterexample {sorted(obs-semi)}")
    require(gen<=obs, f"{name}: generator missing {sorted(gen-obs)}")
    print(f"{name}: leaves={n}, N={N}, conductor={c}, Rdim={len(rb)}")
    print(f"  submodules={len(seen)}, reflexive={len(refl)}, nested reflexive pairs={pairs}")
    print(f"  distinct profiles={len(obs)}, bounded semigroup={len(semi)}, generators={len(gen)} all witnessed")
    print(f"  containment=PASS; semigroup minus rank-one profiles={len(semi-obs)}")
    return obs,semi

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--negative-fixture',action='store_true')
    args=parser.parse_args()
    cases=[
        ("three-leaf unequal-depth",((0,1),2),2),
        ("four-leaf two clusters",((0,1),(2,3)),2),
        ("three-leaf three-level",(((0,1),),2),3),
    ]
    for name,tree,N in cases:
        obs,semi=verify_tree(name,tree,N)
        if args.negative_fixture:
            corrupt=(1,2)+(0,)*(len(next(iter(obs)))-2)
            obs.add(corrupt)
            require(obs<=semi, f"negative fixture rejected: {corrupt}")
            # Use a different status if an implementation regression accepts it.
            sys.stdout.flush()
            print(f"FAIL: negative fixture unexpectedly accepted: {corrupt}",
                  file=sys.stderr, flush=True)
            sys.exit(2)
    print("PASS: finite exhaustive replay; no general-rank or infinite-precision proof.")
if __name__=='__main__':
    try:
        main()
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
