#!/usr/bin/env python3
"""Finite free-lattice replay of the maximal-face cone construction.

Exhausts labeled simplicial complexes on 1..5 vertices with every vertex
present, via their antichains of nonempty facets. Small-coefficient
witness enumeration is independent of the direct face-membership test.
Nonfaces are excluded by the common-support argument, NOT by claiming
that a finite coefficient search exhausts unbounded integer solutions.
No Picard-group realization, algebraic geometry, or all-n proof follows.
"""
import argparse
import itertools
import math
import sys
from functools import lru_cache


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def facets_with_all_vertices(n):
    """Generate every canonical antichain of nonempty subsets once."""
    universe = (1 << n) - 1

    def visit(first, facets, covered):
        if covered == universe:
            yield facets
        for f in range(first, universe + 1):
            # Antichain: neither mask is a subset of the other.
            if all((f & g) != f and (f & g) != g for g in facets):
                yield from visit(f + 1, facets + (f,), covered | f)

    yield from visit(1, (), 0)


def incidence(facets, n):
    return tuple(tuple(k for k, f in enumerate(facets) if f & (1 << i))
                 for i in range(n))


def unit(dim, j):
    return tuple(int(k == j) for k in range(dim))


def add_vectors(v, w):
    return tuple(a + b for a, b in zip(v, w))


def scale_vector(a, v):
    return tuple(a * x for x in v)


def sum_vectors(vectors, coefficients):
    require(len(vectors) == len(coefficients) and bool(vectors),
            "invalid coefficient window")
    return tuple(sum(c * x for c, x in zip(coefficients, coordinates))
                 for coordinates in zip(*vectors))


@lru_cache(maxsize=None)
def directions(dim, J):
    require(bool(J), "vertex has no associated maximal face")
    anchor = J[0]
    basis = [unit(dim, anchor)]
    for k in J[1:]:
        v = tuple(int(a == k) - int(a == anchor) for a in range(dim))
        basis.extend((v, scale_vector(-1, v)))
    return tuple(basis)


@lru_cache(maxsize=None)
def small_positive_sums(dim, J):
    """Enumerate ALL coefficient tuples in {1,2} for this generator group."""
    D = directions(dim, J)
    out = set()
    for coeff in itertools.product((1, 2), repeat=len(D)):
        out.add(sum_vectors(D, coeff))
    require(all(any(v) for v in out), "positive sums unexpectedly include zero")
    return frozenset(out)


def support(v):
    return {i for i, a in enumerate(v) if a}


def common_support(chosen, Js, dim):
    """Any common vector has support in this intersection."""
    out = set(range(dim))
    for i in chosen:
        out.intersection_update(Js[i])
    return out


def face_direct(mask, facets):
    return any((mask & f) == mask for f in facets)


def verify_scaled_groups(dim, Js):
    """Every point in every scaled group is distinct across the 2n groups."""
    groups = []
    occupied = set()
    for i, J in enumerate(Js, 1):
        D = directions(dim, J)
        require(len(D) == len(set(D)), "unscaled group contains duplicate points")
        pair = []
        for a in (2 * i, 2 * i + 1):
            group = tuple(scale_vector(a, v) for v in D)
            require(all(max(map(abs, v)) == a for v in group),
                    "scaled vector has unexpected norm")
            require(len(group) == len(set(group)), "duplicate point within scaled group")
            require(not occupied.intersection(group),
                    "scaled groups intersect")
            occupied.update(group)
            pair.append((a, group))
        groups.append(tuple(pair))
    return tuple(groups)


def explicit_coefficients(J, f, units):
    """Strictly positive coefficients with sum units * e_f."""
    require(f in J and units > 0, "invalid explicit witness")
    coefficients = [units]  # anchor coefficient gives coordinate sum.
    for k in J[1:]:
        # e_f-e_anchor is the positive member of the f-pair, when needed.
        coefficients.extend((1 + units if k == f else 1, 1))
    return tuple(coefficients)


def verify_complex(n, facets):
    dim = len(facets)
    Js = incidence(facets, n)
    small = [small_positive_sums(dim, J) for J in Js]
    groups = verify_scaled_groups(dim, Js)
    common_multiple = math.lcm(*range(2, 2*n + 2))
    face_count = nonface_count = witness_count = 0

    # Verify the general support obstruction on the actual generator vectors:
    # all supported inside J and coordinate sum of the anchor is one, with
    # all other sums zero. Thus any strictly positive sum is NONZERO,
    # regardless of the size of the positive integer coefficients.
    for i, J in enumerate(Js):
        D = directions(dim, J)
        require(all(support(v) <= set(J) for v in D), "generator outside support")
        require(sum(D[0]) == 1 and all(sum(v) == 0 for v in D[1:]),
                "generator coordinate-sum law failed")
        for scale, group in groups[i]:
            require(all(support(v) <= set(J) for v in group),
                    "scaled generator outside support")
            require(sum(group[0]) == scale and all(sum(v) == 0 for v in group[1:]),
                    "scaled coordinate-sum law failed")

    for mask in range(1 << n):
        chosen = tuple(i for i in range(n) if mask & (1 << i))
        direct = face_direct(mask, facets)
        # For the empty set there are no constraints; e_0 is a witness.
        if not chosen:
            found = True
        else:
            found = bool(set.intersection(*(set(small[i]) for i in chosen)))
        require(found == direct,
                f"small witness mismatch: n={n}, facets={facets}, subset={mask}")
        common = common_support(chosen, Js, dim)
        require(bool(common) == direct,
                f"support obstruction mismatch: n={n}, facets={facets}, subset={mask}")
        if not direct:
            # This is an unbounded exclusion by support, NOT a search bound.
            require(not common, "nonface has common support")
            nonface_count += 1
            continue
        face_count += 1
        f = min(common)
        target = scale_vector(common_multiple, unit(dim, f))
        require(any(target), "selected witness is zero")
        for i in chosen:
            for scale, group in groups[i]:
                require(common_multiple % scale == 0, "nonintegral scaled coefficient")
                coefficients = explicit_coefficients(Js[i], f, common_multiple // scale)
                require(all(a > 0 for a in coefficients), "witness coefficient not positive")
                require(sum_vectors(group, coefficients) == target,
                        f"scaled common witness failed: facets={facets}, subset={mask}, vertex={i}")
                witness_count += 1
    require(face_count + nonface_count == 1 << n, "subset enumeration incomplete")
    return face_count, nonface_count, witness_count


def negative_fixture():
    # Two isolated vertices: there can be no nonzero common-support vector.
    n, facets, mask = 2, (1, 2), 3
    Js = incidence(facets, n)
    actual = bool(set.intersection(*(set(small_positive_sums(2, J)) for J in Js)))
    corrupt = True
    require(actual == corrupt,
            f"negative fixture rejected: facets={facets}, subset={mask}, "
            f"small-witness={actual}, corrupt={corrupt}")
    print("FAIL: negative fixture unexpectedly accepted", file=sys.stderr, flush=True)
    return 2


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--negative-fixture", action="store_true")
    args = parser.parse_args()
    if args.negative_fixture:
        return negative_fixture()

    # Independently known counts of labeled complexes in which every
    # vertex occurs, with the empty face included.
    expected_complexes = (1, 2, 9, 114, 6894)
    totals = [0, 0, 0, 0]
    for n in range(1, 6):
        complexes = faces = nonfaces = witnesses = 0
        seen = set()
        for facets in facets_with_all_vertices(n):
            require(facets not in seen, "duplicate facet antichain")
            seen.add(facets)
            complexes += 1
            a, b, c = verify_complex(n, facets)
            faces += a
            nonfaces += b
            witnesses += c
        require(complexes == expected_complexes[n-1],
                f"unexpected number of complexes on {n} vertices: {complexes}")
        print(f"n={n}: complexes={complexes}, subsets={faces+nonfaces}, "
              f"faces={faces}, nonfaces={nonfaces}, scaled witnesses={witnesses}")
        totals = [a+b for a,b in zip(totals, (complexes, faces, nonfaces, witnesses))]
    complexes, faces, nonfaces, witnesses = totals
    print(f"Total: complexes={complexes}, subsets={faces+nonfaces}, "
          f"faces={faces}, nonfaces={nonfaces}, scaled witnesses={witnesses}")
    print("All 2n scaled point groups pairwise disjoint for every complex.")
    print("PASS: finite free-lattice replay; nonfaces excluded by support, not bounded search.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except VerificationError as exc:
        sys.stdout.flush()
        print(f"FAIL: {exc}", file=sys.stderr, flush=True)
        sys.exit(1)
