"""Finite binary jet tests and integer cyclic-word checks. Standard library only."""
import sys
from math import prod
from random import Random


def check(ok, message):
    if not ok:
        raise SystemExit("FAIL: " + message)


# Matrices over F_2 are lists of columns, bit i = row i.
def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def apply(matrix, x):
    y = 0
    while x:
        bit = x & -x
        y ^= matrix[bit.bit_length() - 1]
        x ^= bit
    return y


def direct(j, h, r):
    # s=2r and D=t^2 (J+tH+...). K0=J^r. For X=D^(r-1),
    # only the first two coefficients B+tA of (J+tH)^(r-1) survive.
    f = len(j)
    b, a = [1 << i for i in range(f)], [0] * f
    for _ in range(r - 1):
        a = [apply(j, x) ^ apply(h, y) for x, y in zip(a, b)]
        b = [apply(j, y) for y in b]
    if any(apply(j, y) for y in b):
        return False
    # Allow v=v0+t v1. Project ker((B,0),(A,B)) onto v0:
    # its dimension is f - rank(full matrix) + rank(B).
    full = [x | (y << f) for x, y in zip(b, a)] + [x << f for x in b]
    return rank(full) == f + rank(b)


def block_test(r, lengths, rng, exhaustive):
    # Jordan arrows go from the first toward the last vector of each block.
    f, g = sum(lengths), len(lengths)
    j, top, end = [], [], []
    for size in lengths:
        top.append(len(j))
        j.extend(1 << (top[-1] + i + 1) for i in range(size - 1))
        end.append(len(j))
        j.append(0)
    mask = (1 << f) - 1
    allowed = all(size in (r-1, r) for size in lengths)
    if exhaustive:
        cases = 1 << (f*f)
        copies = 1 << (f*f - g*g)
    else:
        # Fix every possible induced g by g matrix once per random complement.
        copies = 3
        cases = copies << (g*g)
    accepted = 0
    for i in range(cases):
        if exhaustive:
            h = [(i >> (f*c)) & mask for c in range(f)]
        else:
            h = [rng.getrandbits(f) for _ in range(f)]
            for c, col in enumerate(end):
                for a, row in enumerate(top):
                    h[col] &= ~(1 << row)
                    h[col] |= ((i >> (c*g+a)) & 1) << row
        induced = [sum(((h[col] >> row) & 1) << a
                       for a, row in enumerate(top)) for col in end]
        actual = direct(j, h, r)
        check(actual == (allowed and rank(induced) == g), "jet equivalence")
        accepted += int(actual)
    expected = copies * prod((1 << g) - (1 << i) for i in range(g)) if allowed else 0
    check(accepted == expected, "first-order fiber count")
    return cases, accepted


def jets():
    rng = Random(334)
    for f in (3, 4):
        total, passed = block_test(4, (f,), rng, True)
        print(f"PASS exhaustive binary jets r=4 f={f}: {passed}/{total} saturated")
    total = passed = 0
    for r in (4, 8):
        for lengths in ((r-1, r), (r, r), (r-1, r-1), (r, r-1, r),
                        (r-2, r), (1, r-1, r), (r+1,), (r-2, r-2)):
            cases, hits = block_test(r, lengths, rng, False)
            total += cases
            passed += hits
    print(f"PASS sampled binary jets r=4,8: {passed}/{total} saturated (16 types)")


def cyclic_test(f, d, r, s):
    w = [((i+1)*d)//f - (i*d)//f for i in range(f)]
    check(sum(w) == d, "weight total")
    # Actual cyclic shift exponents via r individual steps, not floor bounds.
    windows = [0] * f
    for step in range(r-1):
        windows = [x + w[(i+step) % f] for i, x in enumerate(windows)]
    upper = max(windows)
    lower = min(x + w[(i+r-1) % f] for i, x in enumerate(windows))
    actual = upper < s and lower > s
    check(actual == (f*(s+1) <= r*d and (r-1)*d <= f*(s-1)), "cyclic windows")
    check(not actual or min(w) >= 2, "letter lower bound")


def integer_tests():
    pairs = words = feasible = 0
    for p, powers in ((2, [2, 4, 8, 16, 32, 64]),
                      (3, [3, 9, 27, 81]), (5, [5, 25, 125])):
        for r in powers:
            if r < 3:
                continue
            for s in powers:
                limit = max(r*r, 64)
                # Generate the semigroup by addition from zero.
                if s <= r:
                    generators = []
                elif s == 2*r:
                    check(p == 2, "boundary characteristic")
                    generators = [r-1, r]
                else:
                    k = s // r
                    m = (r-2)//(k-1) + 1
                    generators = list(range(m, 2*m))
                reachable = [True]
                for f in range(1, limit+1):
                    lo = (f*(s+1)+r-1)//r
                    hi = f*(s-1)//(r-1)
                    reachable.append(any(h <= f and reachable[f-h] for h in generators))
                    check(reachable[f] == (lo <= hi), "semigroup membership")
                    pairs += 1
                    feasible += int(lo <= hi)
                    if f <= 20 or f in (r-1, r, r+1):
                        for d in sorted({lo-1, lo, hi, hi+1}):
                            cyclic_test(f, d, r, s)
                            words += 1
                if s == 2*r:
                    check(max(i for i, b in enumerate(reachable) if not b)
                          == r*(r-1) - r - (r-1), "last gap")
    print(f"PASS integer tests: {feasible}/{pairs} feasible triples; {words} cyclic words")


def main():
    if sys.argv[1:] == ["--negative-control"]:
        # A single length-3 block with no first-order term at r=4.
        check(direct([2, 4, 0], [0, 0, 0], 4),
              "false claim: Jordan lengths alone suffice")
        raise SystemExit(2)
    check(len(sys.argv) == 1, "unexpected argument")
    jets()
    integer_tests()


if __name__ == "__main__":
    main()
