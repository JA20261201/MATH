#!/usr/bin/env python3
"""Finite arithmetic replay of the bundle-width criterion.

The determinant classes here are elements of finite cyclic groups, not
actual Picard groups; no existence assertion for bundles or morphisms is
tested. Positive combinations are enumerated modulo the group order.
A separate rank-slot/class-allocation model is compared to the stated
width criterion and the four-corner optimum. The Hessenberg check uses
literal Leibniz determinants in finite commutative rings.
"""
import argparse
import itertools
import math
import sys
from dataclasses import dataclass
from functools import lru_cache


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


@lru_cache(maxsize=None)
def positive_classes(mod, drops):
    """drops: tuple of (point class, required positive multiplicity)."""
    # One complete period per coefficient after its required lower bound.
    return frozenset(sum(p*m for (p, _), m in zip(drops, multiplicities)) % mod
                     for multiplicities in itertools.product(
                         *(range(low, low + mod) for _, low in drops)))


def generated_subgroup(mod, drops):
    """Independent closure computation in the finite additive group."""
    seen = {0}
    queue = [0]
    while queue:
        a = queue.pop()
        for p, _ in drops:
            b = (a+p) % mod
            if b not in seen:
                seen.add(b)
                queue.append(b)
    return frozenset(seen)


def gcd_classes(mod, drops):
    g = math.gcd(mod, *(p for p, _ in drops))
    return frozenset(range(0, mod, g))


def verify_class_models():
    cases = memberships = 0
    # Include empty collections, zero point classes, repeating point
    # classes, and all positive lower bounds 1..3.
    for mod in range(1, 7):
        choices = tuple(itertools.product(range(mod), range(1, 4)))
        for count in range(4):
            for drops in itertools.product(choices, repeat=count):
                actual = positive_classes(mod, drops)
                require(actual == generated_subgroup(mod, drops) == gcd_classes(mod, drops),
                        f"positive-combination mismatch mod={mod}, drops={drops}")
                cases += 1
                memberships += mod
    print(f"Cyclic determinant models: moduli=1..6, lists={cases}, "
          f"residue memberships={memberships}; positive combinations=generated subgroup")


@dataclass(frozen=True)
class Label:
    a: int
    b: int
    # Each triple is (point class, point rank in A, point rank in B).
    points: tuple


def rank_drops(d, label, side):
    generic = label.a if side == 0 else label.b
    require(generic == d, "square determinant tested on a non-full generic block")
    return tuple((point[0], d-point[side+1]) for point in label.points
                 if point[side+1] < d)


def shortage(d, label):
    return max(0, d-label.a-label.b, *(d-r-s for _, r, s in label.points))


def square_test(d, mod, delta, labels):
    for label in labels:
        for side, generic in enumerate((label.a, label.b)):
            if generic == d and delta not in gcd_classes(mod, rank_drops(d, label, side)):
                return False
    return True


def criterion(d, mod, delta, labels, c, h):
    H = max(max(x.a, x.b) for x in labels)
    t = max(shortage(d, x) for x in labels)
    if c < t or h < H:
        return False
    if h == d and not square_test(d, mod, delta, labels):
        return False
    if delta != 0:
        for x in labels:
            if c+x.a+x.b == d and not (0 < x.a < h or 0 < x.b < h):
                return False
    return True


@lru_cache(maxsize=None)
def allocations(mod, rank, h):
    # In the finite model an empty or fully occupied target block has
    # only trivial determinant freedom, while an intermediate block
    # has an available arbitrary class.
    return (0,) if rank in (0, h) else tuple(range(mod))


@lru_cache(maxsize=None)
def sum_classes(mod, a, b, h):
    return frozenset((u+v) % mod for u in allocations(mod, a, h)
                     for v in allocations(mod, b, h))


def actual_label_model(d, mod, delta, label, c, h):
    # Check local row capacities directly at each point and at the generic point.
    rank_pairs = ((label.a, label.b),) + tuple((r, s) for _, r, s in label.points)
    if any(max(r, s) > h or c+r+s < d for r, s in rank_pairs):
        return False
    # At square width, enumerate actual positive multiplicity residues
    # separately for each full-rank block, rather than using a gcd test.
    if h == d:
        for side, generic in enumerate((label.a, label.b)):
            if generic == d and delta not in positive_classes(mod, rank_drops(d, label, side)):
                return False
    # For a saturated rank allocation, explicitly enumerate all splits of
    # the determinant class across the two block allocations.
    if c+label.a+label.b == d:
        if delta not in sum_classes(mod, label.a, label.b, h):
            return False
    return True


@lru_cache(maxsize=None)
def width_pairs(d):
    # t,H≤d. The corner (t+1,H+1) has cost ≤2d+2, so a coordinate
    # beyond this search bound can never improve the optimal cost.
    return tuple(sorted(itertools.product(range(2*d+3), repeat=2),
                        key=lambda pair: (sum(pair), pair[0], pair[1])))


@lru_cache(maxsize=None)
def label_masks(d, mod, delta, label):
    actual = stated = 0
    for j, (c, h) in enumerate(width_pairs(d)):
        if actual_label_model(d, mod, delta, label, c, h):
            actual |= 1 << j
        if criterion(d, mod, delta, (label,), c, h):
            stated |= 1 << j
    require(actual == stated,
            f"width criterion mismatch d={d}, mod={mod}, delta={delta}, label={label}")
    return actual, stated


def check_dataset(d, mod, delta, labels):
    H = max(max(x.a, x.b) for x in labels)
    t = max(shortage(d, x) for x in labels)
    pairs = width_pairs(d)
    full = (1 << len(pairs)) - 1
    actual = stated = full
    for label in labels:
        ma, ms = label_masks(d, mod, delta, label)
        actual &= ma
        stated &= ms
    require(actual == stated and actual != 0, "multi-label model or feasibility mismatch")
    best_pair = pairs[(actual & -actual).bit_length()-1]
    brute_optimum = sum(best_pair)
    corners = tuple(itertools.product((t, t+1), (H, H+1)))
    feasible_corners = tuple(p for p in corners if criterion(d, mod, delta, labels, *p))
    require((t+1, H+1) in feasible_corners, "upper-right corner unexpectedly infeasible")
    corner_optimum = min(map(sum, feasible_corners))
    require(brute_optimum == corner_optimum,
            f"corner optimum mismatch d={d}, mod={mod}, delta={delta}, labels={labels}")
    excess = brute_optimum - t - H
    exact_two = (H == d and not square_test(d, mod, delta, labels) and
                 delta != 0 and any(x.a == x.b == 0 for x in labels))
    require(excess in (0, 1, 2) and (excess == 2) == exact_two,
            f"exact +2 criterion mismatch d={d}, mod={mod}, delta={delta}, labels={labels}")
    return excess


def labels_with_points(d, mod, point_count):
    for a, b in itertools.product(range(d+1), repeat=2):
        choices = tuple(itertools.product(range(mod), range(a+1), range(b+1)))
        for points in itertools.product(choices, repeat=point_count):
            yield Label(a, b, points)


def verify_widths():
    totals = [0, 0, 0]
    datasets = 0
    # Every single-label dataset in these actual rank/point/class windows.
    for d in range(1, 4):
        for mod in range(1, 5):
            for point_count in range(2 + int(d <= 2)):
                for label in labels_with_points(d, mod, point_count):
                    for delta in range(mod):
                        totals[check_dataset(d, mod, delta, (label,))] += 1
                        datasets += 1
    print(f"Single-label widths: datasets={datasets}, excess counts={tuple(totals)}")
    # Exhaust all unordered two-label datasets with zero or one point per
    # label; repeated labels allowed. Each label has its own rank-drop data.
    totals = [0, 0, 0]
    datasets = 0
    for d in range(1, 3):
        for mod in range(1, 4):
            labels = tuple(labels_with_points(d, mod, 0)) + tuple(labels_with_points(d, mod, 1))
            for pair in itertools.combinations_with_replacement(labels, 2):
                for delta in range(mod):
                    totals[check_dataset(d, mod, delta, pair)] += 1
                    datasets += 1
    info = label_masks.cache_info()
    print(f"Two-label widths: datasets={datasets}, excess counts={tuple(totals)}")
    print(f"Local width masks: {info.currsize} independently enumerated; "
          "four corners and exact +2 criterion PASS")


@dataclass(frozen=True)
class Ring:
    name: str
    size: int
    add: object
    mul: object
    neg: object

    def power(self, x, k):
        z = 1
        for _ in range(k):
            z = self.mul(z, x)
        return z


def integer_ring(mod):
    return Ring(f"Z/{mod}", mod, lambda a,b: (a+b) % mod,
                lambda a,b: (a*b) % mod, lambda a: (-a) % mod)


def dual_numbers():
    # a+b*e with e^2=0, bit0=a, bit1=b.
    return Ring("F2[e]/e^2", 4, lambda a,b: a ^ b,
                lambda a,b: ((a & b) & 1) |
                ((((a & 1)*((b >> 1) & 1)) ^ (((a >> 1) & 1)*(b & 1))) << 1),
                lambda a: a)


@lru_cache(maxsize=None)
def signed_permutations(k):
    return tuple((p, sum(p[i] > p[j] for i in range(k) for j in range(i+1,k)) % 2)
                 for p in itertools.permutations(range(k)))


def determinant(R, matrix):
    """Direct Leibniz expansion, independent of the bidiagonal formula."""
    k = len(matrix)
    total = 0
    for p, odd in signed_permutations(k):
        term = 1
        for i, j in enumerate(p):
            term = R.mul(term, matrix[i][j])
        total = R.add(total, R.neg(term) if odd else term)
    return total


def hessenberg(R, x, y, coeff):
    k = len(coeff)-1
    rows = [[0]*k for _ in range(k)]
    for i in range(k-1):
        rows[i][i] = x
        rows[i][i+1] = R.neg(y)
    for j in range(k):
        rows[-1][j] = R.mul(coeff[j], y)
    rows[-1][-1] = R.add(rows[-1][-1], R.mul(coeff[k], x))
    return rows


def desired(R, x, y, coeff):
    k = len(coeff)-1
    total = 0
    for i, a in enumerate(coeff):
        term = R.mul(a, R.mul(R.power(x, i), R.power(y, k-i)))
        total = R.add(total, term)
    return total


def verify_hessenberg():
    total = 0
    for R in tuple(integer_ring(m) for m in range(2,6)) + (dual_numbers(),):
        for k in range(1, 5):
            count = 0
            for x, y in itertools.product(range(R.size), repeat=2):
                ideal = {R.add(R.mul(a,x), R.mul(b,y))
                         for a,b in itertools.product(range(R.size), repeat=2)}
                for coeff in itertools.product(range(R.size), repeat=k+1):
                    matrix = hessenberg(R, x, y, coeff)
                    require(all(v in ideal for row in matrix for v in row),
                            "Hessenberg entry outside the generated ideal")
                    actual = determinant(R, matrix)
                    expected = desired(R, x, y, coeff)
                    require(actual == expected,
                            f"Hessenberg counterexample ring={R.name}, k={k}, x={x}, y={y}, coeff={coeff}")
                    count += 1
            print(f"Hessenberg {R.name}, k={k}: determinants={count}")
            total += count
    print(f"Hessenberg total: {total} direct finite-ring determinants PASS")


def negative_fixture():
    # A failed square test and a trivial-rank label force the +2 corner.
    d, mod, delta = 1, 2, 1
    labels = (Label(1,0,()), Label(0,0,()))
    excess = check_dataset(d, mod, delta, labels)
    corrupt = 1
    require(excess == corrupt,
            f"negative fixture rejected: excess={excess}, corrupt={corrupt}")
    print("FAIL: negative fixture unexpectedly accepted", file=sys.stderr, flush=True)
    return 2


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--negative-fixture", action="store_true")
    args = parser.parse_args()
    if args.negative_fixture:
        return negative_fixture()
    verify_class_models()
    verify_widths()
    verify_hessenberg()
    print("PASS: finite arithmetic/class-allocation models only; no geometric bundle proof.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
