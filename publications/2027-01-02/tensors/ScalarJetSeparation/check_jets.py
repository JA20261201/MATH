#!/usr/bin/env python3
"""Finite F2 replay of first-jet and gate separation examples.

Covectors are bit pairs: 1=e0, 2=e1, 3=e0+e1. Tensor
coordinates are stored as bitsets, with slot 1 the low index bit.
Actual algebra evaluations use independent truncated polynomial
multiplication over F2. This is not an unbounded proof.
"""
import argparse
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise ValueError(message)


def tensor(vectors):
    result, width = 1, 1
    for v in vectors:
        result = (result if v & 1 else 0) ^ ((result << width) if v & 2 else 0)
        width *= 2
    return result


def dot(a, b):
    return (a & b).bit_count() % 2


def basis(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return pivots


def rank(rows):
    return len(basis(rows))


def jets(vectors):
    # Includes zero and both nonzero basis vectors and their sum, not
    # just nonzero or normalized replacements.
    for j in range(len(vectors)):
        for replacement in range(4):
            yield tensor(vectors[:j] + (replacement,) + vectors[j+1:])


def product_separator(forms, rows):
    for row in rows:
        for j in range(len(row)):
            for replacement in range(4):
                test = row[:j] + (replacement,) + row[j+1:]
                value = 1
                for f, v in zip(forms, test):
                    value *= dot(f, v)
                if value:
                    return False
    return True


def restrict(row, slots):
    return tuple(row[j] for j in slots)


def separator_checks(corrupt=False):
    # Component order: owner h0; three competitors; owner h1.
    rows = ((1,1,1,1,1), (3,3,2,1,1), (1,2,3,3,1),
            (2,2,1,2,1), (2,2,2,2,2))
    # v2_0 * v3_0 * (v1_0*v4_0 + v1_1*v4_0 + v1_0*v4_1)
    f0 = (1 << 0) | (1 << 1) | (1 << 8)
    if corrupt:
        f0 ^= 1  # remove the normalization term
    specifications = ((0, 1, (0,1,2,3), f0),
                      (4, 2, (0,2,3,4), 1 << 15))
    rank_info = []
    replaced = evaluation = 0
    for owner, target, slots, f in specifications:
        own = restrict(rows[owner], slots)
        v = tensor(own)
        check(dot(f,v) == 1, f"target normalization failed for label {target-1}")
        rivals = tuple(restrict(row,slots) for c,row in enumerate(rows) if c != owner)
        forbidden = tuple(t for row in rivals for t in jets(row))
        check(all(dot(f,t) == 0 for t in forbidden), f"forbidden first jet for label {target-1}")
        replaced += len(forbidden)
        rank0 = rank(forbidden)
        rank1 = rank(forbidden + (v,))
        check(rank1 == rank0+1, f"rank deletion failed for label {target-1}")
        rank_info.append((rank0,rank1))
        # Verify independent explicit formula on all 4^4 arbitrary vectors.
        for u in product(range(4), repeat=4):
            if owner == 0:
                e = ((u[1]&1)*(u[2]&1) *
                     (((u[0]&1)*(u[3]&1)) ^
                      ((u[0]>>1)*(u[3]&1)) ^
                      ((u[0]&1)*(u[3]>>1))))
            else:
                e = (u[0]>>1)*(u[1]>>1)*(u[2]>>1)*(u[3]>>1)
            check(dot(f,tensor(u)) == e, "explicit formula disagrees with tensor coefficients")
            evaluation += 1
    # Every possible choice of four distinct shared hit slots and
    # every normalized product of four linear forms for target e0.
    products = 0
    for slots in combinations(range(5),4):
        rivals = tuple(restrict(row,slots) for row in rows[1:])
        for forms in product((1,3),repeat=4):
            check(not product_separator(forms,rivals),
                  "unexpected normalized product first-jet separator for h0")
            products += 1
    check(product_separator((2,2,2,2),
                            tuple(restrict(row,(0,2,3,4)) for row in rows[:-1])),
          "h1 product separator failed")
    # No single h0 gate: each slot's rivals span the owner's row.
    for j in range(5):
        rival = tuple(row[j] for row in rows[1:])
        check(rank(rival) == rank(rival + (rows[0][j],)),
              "unexpected h0 single gate")
    return rows, rank_info, replaced, evaluation, products


def mul(a,b,r):
    """Actual product in F2[t]/(t^(r+1)); bit i is coefficient of t^i."""
    val = 0
    for i in range(r+1):
        if b >> i & 1:
            val ^= a << i
    return val & ((1 << (r+1))-1)


def diagonal(rows, radical_labels, reads):
    # Components each have a scalar covector at shared hit slots, and
    # a specified radical linear form times t at the later slots.
    a, m = len(rows[0]), len(rows)
    count = outputs = 0
    for seq in product(range(2),repeat=2*a):
        vals = [1]*m
        for j,h in enumerate(seq):
            for c in range(m):
                if j < a:
                    x = (rows[c][j] >> h) & 1
                else:
                    x = 2 if radical_labels[c] == h else 0
                vals[c] = mul(vals[c],x,a)
        for h, components in enumerate(reads):
            actual = sum((vals[c] >> a) & 1 for c in components) % 2
            expect = int(all(i == h for i in seq))
            check(actual == expect, f"actual diagonal failed: tuple {seq}, label {h}")
            outputs += 1
        count += 1
    return count,outputs


def gate_checks():
    rows = ((3,1),(2,1),(2,2))
    # At slot 1 only c0 can be singled out via a normalized linear form
    # (= coordinate 0); no gate at slot 2 for c0. No other component
    # can serve as a gate detecting h0.
    gates = []
    for j in range(2):
        for c,row in enumerate(rows):
            others = tuple(v[j] for i,v in enumerate(rows) if i != c)
            for f in (1,3):
                if dot(f,row[j]) == 1 and all(dot(f,v) == 0 for v in others):
                    gates.append((j,c,f))
    check(gates == [(0,0,1)], "unexpected set of h0 gates")
    check(not any(all(v == 1 for v in row) for row in rows),
          "gate counterexample has a pure h0 owner")
    return diagonal(rows,(0,0,1),((0,1),(2,)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--negative-fixture",action="store_true")
    args = p.parse_args()
    try:
        rows,ranks,replacements,evals,products = separator_checks(args.negative_fixture)
        if args.negative_fixture:
            raise ValueError("negative fixture unexpectedly passed")
        actual = diagonal(rows,(0,None,None,None,1),((0,),(4,)))
        gate = gate_checks()
        print(f"Forbidden first-jet substitutions: {replacements}; explicit formula evaluations: {evals}")
        print(f"Jet span ranks without/with target: h0 {ranks[0][0]}/{ranks[0][1]}; h1 {ranks[1][0]}/{ranks[1][1]}")
        print(f"Rejected normalized h0 products across all five four-slot subsets: {products}")
        print(f"Five-component actual diagonal: {actual[0]} basis tuples; {actual[1]} output identities")
        print(f"Single-gate/no-pure-owner example: {gate[0]} basis tuples; {gate[1]} output identities")
        print("PASS: finite checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
