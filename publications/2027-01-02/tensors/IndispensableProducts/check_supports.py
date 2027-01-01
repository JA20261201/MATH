#!/usr/bin/env python3
"""Finite realization checks for mixed scalar tables; no external packages.

Use F2, n=2 labels, b=1, a=2, k=4, m=3. Test one representative
of each pair of hit sets up to simultaneous slot permutation (intersection
size 0, 1 or 2). This verifies explicit positive constructions, not
necessity for arbitrary radical maps or the unrestricted classification.
"""
import argparse
from itertools import product
from functools import reduce
from operator import xor, and_


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def add_selected(rows, mask):
    return reduce(xor, (r for i, r in enumerate(rows) if (mask >> i) & 1), 0)


def span(rows):
    return {add_selected(rows, m) for m in range(1 << len(rows))}


def prodrow(u, v):
    # (0,0),(0,1),(1,0),(1,1)
    return sum(1 << (2*i+j) for i,j in product(range(2),repeat=2)
               if (u >> i) & 1 and (v >> j) & 1)


def possibilities(hit_axes):
    target = span(hit_axes)
    return [row for row in product(range(4),repeat=3) if span(row)==target]


def solutions(table,hits,h):
    i,j = hits[h]
    cols = tuple(prodrow(u,v) for u,v in zip(table[i],table[j]))
    goal = prodrow(1 << h,1 << h)
    masks = tuple(m for m in range(8) if add_selected(cols,m)==goal)
    if not masks:
        return None,False
    essential = sum(1 << c for c in range(3)
                    if goal not in span(cols[:c]+cols[c+1:]))
    require(essential==reduce(and_,masks),"indispensable support mismatch")
    return essential,essential in masks


def mul(x,y):
    # F2[t]/(t^3) with coefficient of t^i in bit i.
    return reduce(xor,(x << i for i in range(3) if y >> i & 1),0) & 7


def realize(table,hits,support,damage):
    count=0
    for seq in product(range(2),repeat=4):
        values=[1,1,1]
        for i,h in enumerate(seq):
            for c in range(3):
                s=(table[i][c] >> h) & 1
                use=(support[h] >> c) & 1 and i not in hits[h]
                x=s | (2 if use else 0)
                values[c]=mul(values[c],x)
        for h in range(2):
            mask=0 if h==0 and damage else support[h]
            output=(add_selected(values,mask) >> 2) & 1
            require(output==int(all(i==h for i in seq)),
                    "omitted output support broke the diagonal")
            count+=1
    return count


def run(damage):
    checked=absent=unknown=over=passed=mixed=multi=outputs=0
    for second in ((2,3),(1,2),(0,1)):
        hits=((0,1),second)
        rows=[possibilities(tuple(1 << h for h in range(2) if i in hits[h]))
              for i in range(4)]
        for table in product(*rows):
            checked+=1
            cases=[solutions(table,hits,h) for h in range(2)]
            if any(m is None for m,_ in cases):
                absent+=1
                continue
            if not all(ok for _,ok in cases):
                unknown+=1
                continue
            c0,c1=[m for m,_ in cases]
            if c0 & c1:
                over+=1
                continue
            passed+=1
            mixed+=any(3 in row for row in table)
            multi+=max(c0.bit_count(),c1.bit_count())>=2
            outputs+=realize(table,hits,(c0,c1),damage)
    require(min(absent,unknown,over,passed,mixed,multi)>0,"missing case type")
    require(checked==absent+unknown+over+passed,"accounting mismatch")
    print(f"Tables {checked}; target outside span {absent}; support hypothesis missing {unknown}")
    print(f"Within support hypothesis: over capacity {over}; feasible {passed}")
    print(f"Positive mixed tables {mixed}; multi-component supports {multi}; output identities {outputs}")
    print("PASS: finite tests of supports and positive realizations only")


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--negative-fixture",action="store_true")
    args=p.parse_args()
    try:
        run(args.negative_fixture)
        if args.negative_fixture:
            raise ValueError("negative fixture unexpectedly passed")
    except ValueError as e:
        print(f"FAIL: {e}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
