#!/usr/bin/env python3
"""Finite replay of the orbit-averaging identity and deletion criterion.

Part A works in Z^n/<(1,...,1)> and checks every stabilizer on every
basis vector for named finite permutation groups; finite cyclic target
homomorphisms provide additional tests. Part B uses finite Z/N modules
as a model for deleting a span. Neither part proves a geometric lift,
a Picard-group construction, nor an arbitrary/infinite-group theorem.
"""
import argparse
import itertools
import math
import sys
from collections import deque
from functools import lru_cache


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def symmetric(n):
    return tuple(itertools.permutations(range(n)))


def alternating(n):
    return tuple(p for p in itertools.permutations(range(n))
                 if sum(p[i] > p[j] for i in range(n)
                        for j in range(i+1,n)) % 2 == 0)


def agl(p):
    return tuple(tuple((a*x+b) % p for x in range(p))
                 for a in range(1,p) for b in range(p))


def cyclic(n):
    return tuple(tuple((x+a) % n for x in range(n)) for a in range(n))


def basis(n, j):
    return tuple(int(i == j) for i in range(n))


def quotient(v):
    # Canonical coordinates of Z^n / Z*(1,...,1), no division by n.
    return tuple(x-v[-1] for x in v[:-1])


def weighted(a, v):
    return tuple(a*x for x in v)


def stabilizer(perms, i):
    return tuple(p for p in perms if p[i] == i)


def orbit_sum_vector(stab, n, j):
    counts = [0]*n
    for p in stab:
        counts[p[j]] += 1
    return tuple(counts)


def verify_group(name, n, perms, expected_size):
    require(len(perms) == expected_size == len(set(perms)), f"{name}: group size/uniqueness")
    require(all(sorted(p) == list(range(n)) for p in perms), f"{name}: non-permutation")
    pset = set(perms)
    require(tuple(range(n)) in pset, f"{name}: identity missing")
    require(all(tuple(p[q[i]] for i in range(n)) in pset
                for p in perms for q in perms), f"{name}: group composition not closed")
    basis_checks = stabilizer_counts = hom_checks = 0
    lambdas = set()
    for i in range(n):
        require({p[i] for p in perms} == set(range(n)), f"{name}: not transitive")
        stab = stabilizer(perms, i)
        require(len(stab) * n == len(perms), f"{name}: orbit-stabilizer count")
        require(len(stab) % (n-1) == 0, f"{name}: stabilizer count not divisible")
        lam = len(stab) // (n-1)
        lambdas.add(lam)
        for j in range(n):
            actual = orbit_sum_vector(stab, n, j)
            # Full integer identity on basis vectors, before taking quotient.
            # General m follows algebraically by linearity; finite replay
            # tests every basis column of this integer-linear map.
            mi = int(i == j)
            total = 1
            expected_raw = tuple(lam*((n*mi-total)*int(k==i) + total-mi)
                                 for k in range(n))
            require(actual == expected_raw,
                    f"{name}: wrong stabilizer counts i={i},j={j}")
            stabilizer_counts += n
            lhs = quotient(actual)
            rhs = weighted(lam*(n*mi-total), quotient(basis(n,i)))
            require(lhs == rhs, f"{name}: quotient identity failed i={i},j={j}")
            basis_checks += 1
            # Every map from the free quotient to Z/N can be represented
            # by arbitrary images of its first n-1 basis vectors. Exhaust
            # these maps for degree n≤6; use moduli 2 and 3.
            if n <= 6:
                for mod in (2,3):
                    for values in itertools.product(range(mod), repeat=n-1):
                        mapped_l = sum(a*b for a,b in zip(lhs, values)) % mod
                        mapped_r = sum(a*b for a,b in zip(rhs, values)) % mod
                        require(mapped_l == mapped_r, f"{name}: target homomorphism mismatch")
                        hom_checks += 1
    require(len(lambdas) == 1, f"{name}: inconsistent lambda")
    print(f"{name}: size={len(perms)}, lambda={next(iter(lambdas))}, "
          f"stabilizer counts={stabilizer_counts}, basis identities={basis_checks}, "
          f"cyclic target checks={hom_checks}")
    return basis_checks, hom_checks


def cyclic_counterexample(n):
    """Clear n-1 denominators so failure is genuine over the integers."""
    perms = cyclic(n)
    i,j = 0,1
    stab = stabilizer(perms, i)
    lhs = weighted(n-1, quotient(orbit_sum_vector(stab, n, j)))
    rhs = weighted(len(stab)*(n*int(i==j)-1), quotient(basis(n,i)))
    return lhs, rhs


def verify_orbits():
    groups = []
    for n in range(3,7):
        groups.append((f"S{n}", n, symmetric(n), math.factorial(n)))
    # A3 is not doubly transitive, so start the positive family at A4.
    for n in range(4,7):
        groups.append((f"A{n}", n, alternating(n), math.factorial(n)//2))
    for p in (3,5,7,11):
        groups.append((f"AGL1(F{p})", p, agl(p), p*(p-1)))
    bases = homs = 0
    for name,n,perms,size in groups:
        b,h = verify_group(name,n,perms,size)
        bases += b
        homs += h
    for n in range(3,7):
        lhs,rhs = cyclic_counterexample(n)
        require(lhs != rhs, f"C{n}: non-doubly-transitive control unexpectedly passed")
        print(f"C{n} control: cleared lhs={lhs}, rhs={rhs}; rejected")
    print(f"Orbit totals: groups={len(groups)}, basis identities={bases}, "
          f"cyclic target checks={homs}")


# Additive finite-module analogue of keeping the old subgroup when deleting
# a family of new points. All group calculations are explicit modulo N.
def plus(N, v, w):
    return tuple((a+b) % N for a,b in zip(v,w))


def neg(N, v):
    return tuple((-a) % N for a in v)


def scalar(N, a, v):
    return tuple((a*x) % N for x in v)


def subgroup(N, generators, dim):
    out = {(0,)*dim}
    for v in generators:
        cyclic_v = {scalar(N,a,v) for a in range(N)}
        out = {plus(N,x,y) for x in out for y in cyclic_v}
    return frozenset(out)


@lru_cache(maxsize=None)
def universe(N, dim):
    return tuple(itertools.product(range(N), repeat=dim))


@lru_cache(maxsize=None)
def all_subgroups(N, dim):
    points = universe(N, dim)
    z = (0,)*dim
    start = frozenset({z})
    seen = {start}
    queue = deque([start])
    while queue:
        old = queue.popleft()
        for v in points:
            if v in old:
                continue
            cyc = {scalar(N,a,v) for a in range(N)}
            new = frozenset(plus(N,x,y) for x in old for y in cyc)
            if new not in seen:
                seen.add(new)
                queue.append(new)
    # Deterministic order for reproducibility.
    return tuple(sorted(seen, key=lambda H:(len(H),tuple(sorted(H)))))


def linear_combination(N, coeffs, batch, dim):
    out = (0,)*dim
    for a,v in zip(coeffs,batch):
        out = plus(N,out,scalar(N,a,v))
    return out


@lru_cache(maxsize=None)
def combination_table(N, dim, batch):
    return tuple((c,linear_combination(N,c,batch,dim))
                 for c in itertools.product(range(N), repeat=len(batch)))


def diagonal_relations(N, r):
    return frozenset((a,)*r for a in range(N))


def mod_old_relations(N, dim, old, batch):
    return frozenset(c for c,v in combination_table(N,dim,batch) if v in old)


def injective_old_into_quotient(N, old, deleted):
    # Compute actual quotient cosets of all old elements, not merely
    # intersection sizes. The old subgroup injects iff these are distinct.
    cosets = {frozenset(plus(N,x,y) for y in deleted) for x in old}
    return len(cosets) == len(old)


def verify_deletion_case(N, dim, r):
    points = universe(N,dim)
    old_groups = all_subgroups(N,dim)
    diag = diagonal_relations(N,r)
    good = bad = injective_without_hypothesis = 0
    for prefix in itertools.product(points,repeat=r-1):
        last = neg(N,linear_combination(N,(1,)*(r-1),prefix,dim))
        batch = prefix+(last,)
        require(linear_combination(N,(1,)*r,batch,dim) == (0,)*dim,
                "whole-batch sum is not zero")
        deleted = subgroup(N,batch,dim)
        zero_relations = mod_old_relations(N,dim,frozenset({(0,)*dim}),batch)
        for old in old_groups:
            rels = mod_old_relations(N,dim,old,batch)
            injective = injective_old_into_quotient(N,old,deleted)
            # Independent consistency check: quotient injectivity agrees with
            # trivial intersection, and relation-kernel equality suffices.
            require(injective == (old.intersection(deleted) == {(0,)*dim}),
                    "quotient/coset calculation disagrees with intersection")
            require(injective == (rels == zero_relations),
                    "quotient injectivity disagrees with relation-kernel equality")
            if rels == diag:
                require(injective,
                        f"deletion failed N={N},dim={dim},old={old},batch={batch}")
                good += 1
            else:
                bad += 1
                injective_without_hypothesis += int(injective)
    print(f"Deletion N={N}, dim={dim}, batch={r}: old subgroups={len(old_groups)}, "
          f"hypothesis witnesses={good}, other cases={bad}, "
          f"other-but-injective={injective_without_hypothesis}")
    return good,bad


def verify_deletion_controls():
    N,dim=4,2
    old=subgroup(N,((2,0),),dim)  # old subgroup contains nonzero order-2 torsion
    batch=((1,0),(3,0))
    rels=mod_old_relations(N,dim,old,batch)
    deleted=subgroup(N,batch,dim)
    require(diagonal_relations(N,2) < rels and
            not injective_old_into_quotient(N,old,deleted),
            "extra-relation deletion control failed")
    print("Deletion control 1: extra relation modulo old torsion kills a nonzero old element")
    # A diagonal relation modulo old is insufficient unless the whole batch
    # already sums to zero in the original group.
    old2=subgroup(N,((1,0),),dim)
    batch2=((0,1),(1,3))
    rels2=mod_old_relations(N,dim,old2,batch2)
    require(rels2 == diagonal_relations(N,2) and
            linear_combination(N,(1,1),batch2,dim) != (0,0) and
            not injective_old_into_quotient(N,old2,subgroup(N,batch2,dim)),
            "nonzero whole-sum deletion control failed")
    print("Deletion control 2: full sum zero only modulo old is insufficient")


def verify_deletions():
    good=bad=0
    for N,dim in ((2,2),(2,3),(3,2),(4,2)):
        for r in (2,3):
            a,b=verify_deletion_case(N,dim,r)
            good+=a
            bad+=b
    verify_deletion_controls()
    print(f"Deletion totals: hypothesis witnesses={good}, other cases={bad}")


def negative_fixture():
    lhs,rhs=cyclic_counterexample(3)
    require(lhs == rhs, f"negative fixture rejected: C3 cleared lhs={lhs}, rhs={rhs}")
    print("FAIL: negative fixture unexpectedly accepted",file=sys.stderr,flush=True)
    return 2


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    if args.negative_fixture:
        return negative_fixture()
    verify_orbits()
    verify_deletions()
    print("PASS: finite orbit and deletion models; no general lift or geometric theorem.")
    return 0


if __name__=="__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}",file=sys.stderr,flush=True)
        sys.exit(1)
