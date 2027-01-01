#!/usr/bin/env python3
"""Finite exact replay of prescribed scalar tables for ordered free words.

The Hall condition and a separate brute assignment oracle are compared
on small tables. Successful weighted constructions are tested on every
basis input tuple using actual truncated noncommutative multiplication.
Only finite examples are tested; this is not a general field proof.
"""
import argparse
from itertools import combinations, product
from random import Random


def check(ok, message):
    if not ok:
        raise ValueError(message)


def owners(I, table):
    m = len(table[0])
    return tuple(tuple(c for c in range(m)
                       if all(table[j][c] is not None and table[j][c][0] == h
                              for j in slots))
                 for h, slots in enumerate(I))


def hall(own, b):
    n = len(own)
    for mask in range(1, 1 << n):
        union = set(c for h in range(n) if mask >> h & 1 for c in own[h])
        if mask.bit_count() > b*len(union):
            return False
    return True


def assignment_oracle(own, b, m):
    # Enumerate every assignment (without a Hall-based pruning rule).
    for ass in product(range(m), repeat=len(own)):
        if (all(c in own[h] for h, c in enumerate(ass))
                and all(ass.count(c) <= b for c in range(m))):
            return ass
    return None


def validate(I, table, a, b, p):
    check(len(table) == (b+1)*a and all(len(slots) == a for slots in I),
          "invalid number of slots")
    for j, row in enumerate(table):
        for item in row:
            if item is not None:
                h, w = item
                check(0 <= h < len(I) and j in I[h] and 0 < w < p,
                      "scalar outside prescribed support or invalid weight")


def unweighted_tables(I, k, m):
    choices = [(None,) + tuple((h, 1) for h, slots in enumerate(I) if j in slots)
               for j in range(k) for _ in range(m)]
    for entries in product(*choices):
        yield tuple(entries[j*m:(j+1)*m] for j in range(k))


def poly_mul(x, y, r, p):
    result = {}
    for u, uval in x.items():
        for v, vval in y.items():
            w = u+v
            if len(w) <= r:
                t = (result.get(w, 0) + uval*vval) % p
                if t:
                    result[w] = t
                else:
                    result.pop(w, None)
    return result


def construction(I, table, ass, a, b, p, corrupt=False):
    validate(I, table, a, b, p)
    k, m, n, r = len(table), len(table[0]), len(I), a*b
    letters = {}
    for c in range(m):
        group = [h for h in range(n) if ass[h] == c]
        check(len(group) <= b, "too many assigned letters")
        letters.update({h: i for i, h in enumerate(group)})
    # X[j][c][h] is a sparse polynomial in free words.
    X = []
    for j, row in enumerate(table):
        comps = []
        for c, entry in enumerate(row):
            polys = []
            for h in range(n):
                terms = {}
                if entry is not None and entry[0] == h:
                    terms[()] = entry[1]
                if c == ass[h] and j not in I[h]:
                    terms[(letters[h],)] = 1
                polys.append(terms)
            comps.append(polys)
        X.append(comps)
    reads = []
    for h in range(n):
        c = ass[h]
        weight = 1
        for j in I[h]:
            item = table[j][c]
            check(item is not None and item[0] == h, "assigned nonowner")
            weight = weight * item[1] % p
        reads.append((c, (letters[h],)*r, pow(weight, -1, p)))
    if corrupt:
        c, w, scale = reads[0]
        reads[0] = (c, w, (scale+1) % p)
    basis_cases = values = 0
    for indices in product(range(n), repeat=k):
        res = [{(): 1} for _ in range(m)]
        for j, h in enumerate(indices):
            res = [poly_mul(res[c], X[j][c][h], r, p) for c in range(m)]
        basis_cases += 1
        for h, (c, word, scale) in enumerate(reads):
            actual = res[c].get(word, 0)*scale % p
            expected = int(all(i == h for i in indices))
            check(actual == expected,
                  f"diagonal identity failed at input {indices}, output {h}")
            values += 1
    return basis_cases, values


def table_checks():
    count = feasible = cap_failure = no_owner = basis = values = 0
    partial = 0
    # Exhaust *all* prescribed slot sets and all supported tables, including partial occurrences,
    # in these bounded unweighted configurations.
    for a, b, m, n in ((1,1,1,2), (1,1,2,3), (1,2,2,3), (2,1,2,2)):
        k = (b+1)*a
        choices = tuple(map(frozenset, combinations(range(k), a)))
        for I in product(choices, repeat=n):
            for table in unweighted_tables(I, k, m):
                own = owners(I, table)
                partial += any(0 < sum(table[j][c] is not None and table[j][c][0] == h
                                       for j in I[h]) < a for h in range(n) for c in range(m))
                answer = assignment_oracle(own, b, m)
                predicted = hall(own, b)
                check(predicted == (answer is not None), "Hall matching mismatch")
                count += 1
                feasible += predicted
                if predicted:
                    q, v = construction(I, table, answer, a, b, 2)
                    basis += q
                    values += v
                else:
                    if all(own):
                        cap_failure += 1
                    else:
                        no_owner += 1
    check(0 < feasible < count and cap_failure > 0 and no_owner > 0,
          "table corpus lacks positive or negative matching cases")
    return count, feasible, cap_failure, no_owner, basis, values, partial


def weighted_cases():
    rng = Random(297)
    cases = basis = values = extra = overlaps = zero = reassign = 0
    # Generate genuine feasible tables, using an initial assignment as a
    # witness of nonempty owner sets. Recompute the assignment independently
    # before testing multiplication. Ensure many possible competing owners.
    configs = ((1,1,2,2), (1,2,2,3), (2,1,2,2), (2,2,2,3),
               (1,3,2,4), (2,1,3,3), (3,1,2,2), (1,2,3,4))
    for a,b,m,n in configs:
        k = (b+1)*a
        for p in (2,3,5,7):
            for repetition in range(4):
                pool = [c for c in range(m) for _ in range(b)]
                rng.shuffle(pool)
                initial = tuple(pool[:n])
                I = [None]*n
                for c in range(m):
                    perm = list(range(k))
                    rng.shuffle(perm)
                    for i,h in enumerate(h for h in range(n) if initial[h] == c):
                        I[h] = frozenset(perm[i*a:(i+1)*a])
                table = [[None for _ in range(m)] for _ in range(k)]
                for h, c in enumerate(initial):
                    for j in I[h]:
                        table[j][c] = (h,rng.randrange(1,p))
                for j,row in enumerate(table):
                    candidates = [h for h in range(n) if j in I[h]]
                    for c in range(m):
                        if row[c] is None and candidates and rng.randrange(4) != 0:
                            row[c] = (rng.choice(candidates),rng.randrange(1,p))
                own = owners(I, table)
                ass = assignment_oracle(own,b,m)
                check(hall(own,b) and ass is not None, "generated witness lost")
                reassign += ass != initial
                overlaps += any(I[h] & I[h2] for h in range(n) for h2 in range(h))
                extra += sum(item is not None and ass[item[0]] != c
                             for row in table for c,item in enumerate(row))
                zero += sum(item is None for row in table for item in row)
                q,v = construction(I,table,ass,a,b,p)
                basis += q
                values += v
                cases += 1
    check(extra and overlaps and zero and reassign, "weighted corpus lacks requested variety")
    return cases,basis,values,extra,overlaps,zero,reassign


def negative_fixture():
    # Every label has an owner but the sole component has only one letter.
    I = (frozenset({0}),frozenset({1}))
    table = (((0,1),),((1,1),))
    own = owners(I,table)
    check(all(own) and not hall(own,1) and assignment_oracle(own,1,1) is None,
          "invalid capacity obstruction fixture")
    # A separately legitimate weighted realization with deliberately wrong
    # normalization of its first output functional must fail on a basis tuple.
    table2 = (((0,2),(1,1)),(None,None))
    I2 = (frozenset({0}),frozenset({0}))
    ass = (0,1)
    construction(I2,table2,ass,1,1,3,corrupt=True)
    raise ValueError("negative fixture unexpectedly passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args = parser.parse_args()
    try:
        if args.negative_fixture:
            negative_fixture()
        a = table_checks()
        b = weighted_cases()
        print(f"Supported unweighted table cases: {a[0]}; partial: {a[6]}; Hall-feasible: {a[1]}")
        print(f"Exhaustive feasible F2 table identities: basis tuples {a[4]}; output identities {a[5]}")
        print(f"Hall failures: capacity with all owners {a[2]}; missing owner {a[3]}")
        print(f"Weighted constructions over F2,F3,F5,F7: {b[0]}; basis tuples {b[1]}; output identities {b[2]}")
        print(f"Nonassigned scalar cells: {b[3]}; overlapping-slot examples {b[4]}; zero scalar cells {b[5]}; reassigned witnesses {b[6]}")
        print("PASS: finite checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
