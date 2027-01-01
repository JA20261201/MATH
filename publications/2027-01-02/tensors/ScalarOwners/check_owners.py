#!/usr/bin/env python3
"""Finite bit-linear algebra and path checks for compulsory scalar owners.

Scope: F2 matrices up to 3x3, two-component scalar-support patterns of
length at most 7, and bounded path examples. Not an unbounded theorem
or a numerical/geometry/Lean proof. No runtime assertions are used.
"""
import argparse
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import xor


def require(ok, message):
    if not ok:
        raise ValueError(message)


def span(columns):
    return {reduce(xor, (v for i, v in enumerate(columns) if mask >> i & 1), 0)
            for mask in range(1 << len(columns))}


def possibilities(columns, h, n):
    return {sum(((v & x).bit_count() % 2) << i for i, v in enumerate(columns))
            for x in range(1 << n) if x >> h & 1}


def matrix_checks():
    count = 0
    hit = 0
    nonhit = 0
    avoid = 0
    zero = 0
    two_patterns = set()
    for n in range(1, 4):
        for m in range(1, 4):
            for columns in product(range(1 << n), repeat=m):
                image = span(columns)
                eta = m - columns.count(0) - (len(image).bit_length() - 1)
                for h in range(n):
                    count += 1
                    axis = 1 << h
                    values = possibilities(columns, h, n)
                    mandatory = reduce(lambda x, y: x & y, values)
                    predicted = sum(1 << j for j, v in enumerate(columns) if v == axis)
                    require(mandatory == predicted, "compulsory-axis mismatch")
                    if 0 in columns:
                        zero += 1
                    if axis in image:
                        hit += 1
                        require(0 not in values, "zero support at a hit")
                        require(any(v.bit_count() <= 1 + eta for v in values),
                                "sparse hit support absent")
                        for c in range(m):
                            if not predicted >> c & 1:
                                avoid += 1
                                require(any(not (v >> c & 1) and v.bit_count() <= 1 + eta
                                            for v in values),
                                        "cannot avoid noncompulsory component sparsely")
                        if m == 2:
                            two_patterns.add(tuple(sorted(values)))
                    else:
                        nonhit += 1
                        require(0 in values, "non-hit admits no jointly radical input")
    return count, hit, nonhit, avoid, zero, tuple(sorted(two_patterns))


def support_checks(patterns):
    count = 0
    for k in range(1, 8):
        for slots in combinations_with_replacement(patterns, k):
            # independently enumerate attainable support totals by convolution
            totals = {(0, 0)}
            for slot in slots:
                totals = {(x + (v & 1), y + ((v >> 1) & 1))
                          for x, y in totals for v in slot}
            mandatory = [sum(all(v >> c & 1 for v in slot) for slot in slots)
                         for c in range(2)]
            double = sum(all(v == 3 for v in slot) for slot in slots)
            for a in range(1, k + 2):
                feasible = any(x < a and y < a for x, y in totals)
                criterion = max(mandatory) < a and k + double <= 2 * a - 2
                require(feasible == criterion, "two-component owner criterion mismatch")
                count += 1
    return count


def pure_sets(k, a, max_labels):
    # Generate without labeling duplicates. Every subset collection of the
    # specified sizes has a unique increasing order in choices.
    choices = tuple(combinations(range(k), a))

    def rec(start, used, picks):
        if picks:
            yield picks, used
        if len(picks) == max_labels:
            return
        for i in range(start, len(choices)):
            choice = frozenset(choices[i])
            if not used & choice:
                yield from rec(i + 1, used | choice, picks + (choice,))

    return rec(0, frozenset(), ())


def path_checks():
    count = bad = 0
    for a in (1, 2, 3):
        for k in range(max(3*a, 2*a+2), 4*a+3):
            cap = 4 if a == 1 else (3 if a == 2 else 2)
            for sets, used in pure_sets(k, a, cap):
                # Zero position, if any, must not belong to any pure set.
                for zero in (None, *sorted(set(range(k)) - used)):
                    lost = 0
                    for label in sets:
                        # Test both ends of every pure run, not just one
                        # witness somewhere in the label's set.
                        for i in sorted(label):
                            if i-1 in label:
                                continue
                            j = i+1
                            while j in label:
                                j += 1
                            if (i == 0 or i-1 == zero) and (j == k or j == zero):
                                lost += 1
                                break
                    require(lost <= int(zero is not None),
                            "too many labels without adjacent nonzero complement")
                    count += 1
                    bad += lost
    require(bad > 0, "path corpus failed to contain a lost label")
    return count, bad


def negative():
    # Two independent scalar columns e1 and e0+e1, target axis e0.
    slot = possibilities((2, 3), 0, 2)
    require(slot == {1, 2}, "negative fixture construction broken")
    a, k = 2, 3
    totals = [(sum(v & 1 for v in seq), sum((v >> 1) & 1 for v in seq))
              for seq in product(slot, repeat=k)]
    require(k <= 2*a-1 and all(max(x, y) >= a for x, y in totals),
            "negative fixture has wrong support bound")
    # Deliberately false assertion: a compulsory owner must exist.
    require(any(all(v >> c & 1 for v in slot) for c in range(2)),
            "negative fixture rejected: 2a-1 support can force an active component without a compulsory owner")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture", action="store_true")
    args = parser.parse_args()
    try:
        if args.negative_fixture:
            negative()
            raise ValueError("negative fixture unexpectedly passed")
        count, hit, nonhit, avoid, zero, patterns = matrix_checks()
        support = support_checks(patterns)
        paths, lost = path_checks()
        print(f"F2 matrix-label cases: {count}; hits {hit}; nonhits {nonhit}; zero-column cases {zero}")
        print(f"Sparse avoidance checks: {avoid}")
        print(f"Two-component hit support types: {len(patterns)}; owner-criterion cases: {support}")
        print(f"Path cases (max(3a,2a+2)<=k<=4a+2, a<=3): {paths}; lost labels: {lost}")
        print("PASS: finite checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
