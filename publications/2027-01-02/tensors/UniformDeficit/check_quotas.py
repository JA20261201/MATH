#!/usr/bin/env python3
"""Finite F2 contraction and independent quota checks, not a general proof.

All rank computations use explicit enumeration of vector-space spans.
Schedules use dynamic enumeration of independent masks, not a matroid
union algorithm. No third-party dependencies or runtime assertions.
"""
import argparse
from functools import lru_cache
from itertools import combinations_with_replacement, product
from random import Random


def check(ok, message):
    if not ok:
        raise ValueError(message)


def submasks(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask


def spaces(columns):
    """Span of every sublist, coded as a set of F2 bit vectors."""
    data = [{0}]
    for col in columns:
        data += [s | {v ^ col for v in s} for s in data]
    return data


def dim(space):
    return len(space).bit_length() - 1


def contraction_checks():
    tuples = terminals = clean_cases = subset_checks = 0
    discard_steps = contractions = rank_losses = 0
    for m in range(1, 5):
        for n in range(1, 4):
            whole = (1 << m) - 1
            for columns in product(range(1 << n), repeat=m):
                tuples += 1
                spans = spaces(columns)
                ranks = tuple(map(dim, spans))
                delta = m-ranks[whole]
                # Explore every legal next deletion, deduplicating intermediate
                # discarded masks. All deletion orders ending at a given mask
                # have the same rank and contraction.
                pending = [0]
                visited = {0}
                while pending:
                    d = pending.pop()
                    left = whole ^ d
                    moves = []
                    for s in submasks(left):
                        incr = ranks[d | s] - ranks[d]
                        if 2*s.bit_count() >= 3*incr:
                            moves.append(s)
                            discard_steps += 1
                            check(incr <= 2*(s.bit_count()-incr),
                                  "discard rank charge failed")
                            if d and incr < ranks[s]:
                                contractions += 1
                    check(ranks[d] <= 2*delta, "discarded span exceeds 2delta")
                    if moves:
                        for s in moves:
                            nd = d | s
                            if nd not in visited:
                                visited.add(nd)
                                pending.append(nd)
                        continue
                    terminals += 1
                    for s in submasks(left):
                        check(2*s.bit_count() < 3*(ranks[d | s] - ranks[d]),
                              "residual density violation")
                    for h in range(1 << n):
                        if h in spans[d]:
                            continue
                        clean_cases += 1
                        # Treat discarded indices as free, then explicitly
                        # quotient remaining columns by span(discarded,h).
                        base = spans[d] | {v ^ h for v in spans[d]}
                        base_rank = dim(base)
                        singleton_loops = 0
                        for s in submasks(whole):
                            z = s & left
                            lifted = {x ^ y for x in base for y in spans[z]}
                            rho = (s & d).bit_count() + dim(lifted) - base_rank
                            before = (s & d).bit_count() + ranks[d | z] - ranks[d]
                            if rho < before:
                                rank_losses += 1
                            check(0 <= before-rho <= 1, "axis quotient rank loss")
                            if s.bit_count() == 1:
                                singleton_loops += int(rho == 0)
                            else:
                                subset_checks += 1
                                check(2*rho >= s.bit_count(), "half-rank bound failed")
                        check(singleton_loops <= 1, "multiple singleton loops")
    check(contractions > 0 and rank_losses > 0, "missing nontrivial contractions")
    return tuples, terminals, clean_cases, subset_checks, discard_steps, contractions, rank_losses


def rank_tables(m, n):
    # Distinct rank systems; permutations with identical rank function
    # impose exactly the same conditions on independent selections.
    tables = {tuple(map(dim, spaces(cols)))
              for cols in product(range(1 << n), repeat=m)}
    return tuple(sorted(tables))


@lru_cache(None)
def independent_masks(ranks):
    return tuple(s for s, r in enumerate(ranks) if r == s.bit_count())


def oracle(schedule, m, quota):
    """Independent-set selection by enumerating capped coverage vectors."""
    states = {(0,) * m}
    goal = (quota,) * m
    for ranks in schedule:
        states = {tuple(min(quota, v + (s >> j & 1))
                        for j, v in enumerate(old))
                  for old in states for s in independent_masks(ranks)}
        if goal in states:
            return True
    return goal in states


def inequalities(schedule, m, quota):
    return all(sum(ranks[s] for ranks in schedule) >= quota*s.bit_count()
               for s in range(1, 1 << m))


def schedules():
    cases = positive = dense = dense_fail = 0

    def test(schedule, m, quota):
        nonlocal cases, positive, dense, dense_fail
        actual = oracle(schedule, m, quota)
        criterion = inequalities(schedule, m, quota)
        check(actual == criterion, "subset-rank quota criterion mismatch")
        cases += 1
        positive += actual
        half_rank = all(all(2*ranks[s] >= s.bit_count()
                            for s in range(1, 1 << m) if s.bit_count() >= 2)
                        and sum(ranks[1 << j] == 0 for j in range(m)) <= 1
                        for ranks in schedule)
        if half_rank and len(schedule) >= 2*quota:
            dense += 1
            single = all(sum(ranks[1 << j] for ranks in schedule) >= quota
                         for j in range(m))
            check(actual == single, "singleton reduction mismatch under density")
            dense_fail += not actual

    for m in (1, 2, 3):
        tables = rank_tables(m, 2)
        for length in range(1, 5):
            for schedule in combinations_with_replacement(tables, length):
                for quota in range(1, min(2, length)+1):
                    test(schedule, m, quota)
    rng = Random(295)
    tables = rank_tables(4, 3)
    # Seeded, additional larger schedules with quotas up to 3.
    for _ in range(120):
        length = rng.randrange(2, 7)
        schedule = tuple(rng.choice(tables) for _ in range(length))
        for quota in range(1, min(3, length)+1):
            test(schedule, 4, quota)
    check(0 < positive < cases and 0 < dense_fail < dense,
          "missing either feasible or obstructed schedules")
    return cases, positive, dense, dense_fail


def negative_fixture():
    # Two identical rank-one systems on three nonzero columns:
    # every singleton can be covered, but only two total kills fit.
    ranks = tuple(map(dim, spaces((1, 1, 1))))
    schedule = (ranks, ranks)
    singles = all(sum(t[1 << j] for t in schedule) >= 1 for j in range(3))
    actual = oracle(schedule, 3, 1)
    check(singles and not actual and not inequalities(schedule, 3, 1),
          "invalid negative fixture")
    check(actual == singles,
          "negative fixture rejected: singleton quotas alone miss a three-component obstruction")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--negative-fixture", action="store_true")
    args = p.parse_args()
    try:
        if args.negative_fixture:
            negative_fixture()
            raise ValueError("negative fixture unexpectedly passed")
        a = contraction_checks()
        b = schedules()
        print(f"F2 column tuples (1<=n<=3,1<=m<=4): {a[0]}; terminal discarded masks: {a[1]}")
        print(f"Legal deletion steps: {a[4]}; nontrivial contracted rank changes: {a[5]}")
        print(f"Clean axes: {a[2]}; multisubset half-rank checks: {a[3]}; actual quotient rank losses: {a[6]}")
        print(f"Quota schedules: {b[0]}; feasible: {b[1]}")
        print(f"Density-assured singleton reductions: {b[2]}; obstructed: {b[3]}")
        print("PASS: finite checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
