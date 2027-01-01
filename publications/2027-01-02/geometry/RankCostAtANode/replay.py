#!/usr/bin/env python3
"""Finite F2 replay of split ordinary-node linear algebra.

This enumerates specified small residue matrices and the actual vector sets
of their kernels and graph/preimage extensions, independently of the rank
formulas under test. It also enumerates a small Toeplitz multiplication family.
It does not prove the node classification, globalization, arbitrary field,
arbitrary size, or any geometric statement.
"""
import argparse
import itertools
import sys


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def span(vectors):
    """Enumerate the actual vector set, not a rank by row reduction."""
    out = {0}
    for v in vectors:
        out |= {x ^ v for x in out}
    return out


def dimension(points):
    n = len(points)
    require(n > 0 and (n & (n - 1)) == 0, "non-power-of-two vector-set size")
    return n.bit_length() - 1


def rank(columns):
    return dimension(span(columns))


def apply(columns, coordinate):
    value = 0
    for i, column in enumerate(columns):
        if coordinate & (1 << i):
            value ^= column
    return value


def target_lengths(c, h, d, columns):
    """Actual kernel in k^c (shared) + k^h + k^h."""
    width = c + 2 * h
    require(len(columns) == width and rank(columns) == d, "inadmissible target map")
    common = (1 << c) - 1
    block_x = ((1 << h) - 1) << c
    block_y = ((1 << h) - 1) << (c + h)
    kernel = {v for v in range(1 << width) if apply(columns, v) == 0}
    require(dimension(kernel) == width - d, "target kernel dimension mismatch")
    px = {v & (common | block_x) for v in kernel}
    py = {v & (common | block_y) for v in kernel}
    return (c + h - dimension(px), c + h - dimension(py))


def source_window(c, h):
    """P=R^c+B^h in a common finite Laurent window.

    Each branch has c regular shared-residue coordinates, h pole
    coordinates, and h regular independent coordinates. P has diagonal
    common residues and independently arbitrary regular B-coordinates.
    """
    bwidth = c + 2 * h
    base = [(1 << i) | (1 << (bwidth + i)) for i in range(c)]
    base += [1 << (c + h + i) for i in range(h)]
    base += [1 << (bwidth + c + h + i) for i in range(h)]
    p = span(base)
    # Representatives for (P:m)/P. A common-block residue difference
    # is represented on one branch; X and Y are independent poles.
    lifts = [1 << i for i in range(c)]
    lifts += [1 << (c + i) for i in range(h)]
    lifts += [1 << (bwidth + c + i) for i in range(h)]
    return p, lifts, bwidth


def source_lengths(c, h, d, columns):
    """Inject the transpose and enumerate the actual intermediate module."""
    width = c + 2 * h
    require(len(columns) == width and rank(columns) == d, "inadmissible source injection")
    p, lifts, bwidth = source_window(c, h)
    # Each transposed row is a vector of the quotient coordinate space.
    rows = [sum(1 << i for i, col in enumerate(columns) if col & (1 << j))
            for j in range(d)]
    lifted_rows = [apply(lifts, row) for row in rows]
    # Multiplication by the branch conductor generators raises poles
    # to regular coordinates; every such image must already lie in P.
    for branch in (0, 1):
        pole_mask = ((1 << h) - 1) << (branch*bwidth + c)
        require(all(((v & pole_mask) << h) in p for v in lifted_rows),
                "source extension not annihilated by the conductor modulo P")
    added = span(lifted_rows)
    q = {x ^ y for x in p for y in added}
    require(p <= q and dimension(q) - dimension(p) == d,
            "source extension is not an injection of the promised quotient")
    mx = (1 << bwidth) - 1
    my = mx << bwidth
    # Actual projection sets; common residues were already present in P.
    return tuple(dimension({v & mask for v in q}) -
                 dimension({v & mask for v in p}) for mask in (mx, my))


def check_matrix(c, h, d, columns):
    x = columns[c:c+h]
    y = columns[c+h:]
    expected_target = (d - rank(y), d - rank(x))
    expected_source = (rank(x), rank(y))
    actual_target = target_lengths(c, h, d, columns)
    actual_source = source_lengths(c, h, d, columns)
    require(actual_target == expected_target,
            f"target counterexample c={c}, h={h}, d={d}, cols={columns}: "
            f"actual={actual_target}, expected={expected_target}")
    require(actual_source == expected_source,
            f"source counterexample c={c}, h={h}, d={d}, cols={columns}: "
            f"actual={actual_source}, expected={expected_source}")
    return actual_target, actual_source


def verify_case(c, h, d):
    total = accepted = 0
    target_profiles = set()
    source_profiles = set()
    for columns in itertools.product(range(1 << d), repeat=c + 2*h):
        total += 1
        if rank(columns) != d:
            continue
        accepted += 1
        t, s = check_matrix(c, h, d, columns)
        target_profiles.add(t)
        source_profiles.add(s)
    require(accepted > 0, "case unexpectedly has no full-rank matrices")
    target_text = ",".join(f"({a},{b})" for a,b in sorted(target_profiles))
    source_text = ",".join(f"({a},{b})" for a,b in sorted(source_profiles))
    print(f"c={c} h={h} d={d}: matrices={total}, full-rank={accepted}")
    print(f"  target lengths: {target_text}")
    print(f"  source lengths: {source_text}")
    return total, accepted


def polynomial_multiply(g, v):
    """Direct coefficient convolution of two finite F2 polynomials."""
    result = 0
    for i in range(g.bit_length()):
        for j in range(v.bit_length()):
            if ((g >> i) & 1) and ((v >> j) & 1):
                result ^= 1 << (i + j)
    return result


def verify_toeplitz():
    trials = 0
    for width in range(1, 6):
        for d in range(1, 5):
            for g in range(1, 1 << width):
                # Multiplication has Toeplitz columns: shifted copies of g.
                cols = tuple(g << j for j in range(d))
                image = {polynomial_multiply(g, v) for v in range(1 << d)}
                require(image == span(cols), "Toeplitz/convolution image mismatch")
                require(dimension(image) == d, "nonzero polynomial lost rank")
                require(all(v < 1 << (width + d - 1) for v in image),
                        "Toeplitz output exceeds coefficient window")
                trials += 1
            require(dimension({polynomial_multiply(0, v)
                               for v in range(1 << d)}) == 0,
                    "zero polynomial incorrectly has nonzero rank")
    print(f"Toeplitz shifts: {trials} nonzero-polynomial matrices full rank; zero controls PASS")


def negative_fixture():
    c, h, d = 1, 1, 1
    columns = (1, 0, 0)
    actual_t, actual_s = check_matrix(c, h, d, columns)
    require(actual_t == (1, 1) and actual_s == (0, 0),
            "negative control does not separate common residue effects")
    # Deliberately confuse the target and source formula for the common block.
    if actual_s != actual_t:
        raise VerificationError(
            f"negative fixture rejected: source={actual_s}, corrupt={actual_t}")
    print("FAIL: negative fixture unexpectedly accepted", file=sys.stderr, flush=True)
    return 2


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--negative-fixture", action="store_true")
    args = parser.parse_args()
    if args.negative_fixture:
        return negative_fixture()
    # Exhaust every matrix in these declared windows, not selected examples.
    cases = [
        (c, h, d)
        for c, h in ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2),
                     (2, 0), (2, 1))
        for d in range(min(c + 2*h, 3) + 1)
    ]
    matrices = full_rank = 0
    for c, h, d in cases:
        total, accepted = verify_case(c, h, d)
        matrices += total
        full_rank += accepted
    print(f"Residue replay: cases={len(cases)}, matrices={matrices}, "
          f"full-rank checked for both ends={full_rank}")
    # C-only quotient: losses differ between the fixed target and source.
    t, s = check_matrix(1, 1, 1, (1, 0, 0))
    require(t == (1, 1) and s == (0, 0), "common-block negative control failed")
    print(f"Common-block control: fixed-target={t}, fixed-source={s}")
    verify_toeplitz()
    print("PASS: finite F2 residue replay only; no general-rank or geometric proof.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
