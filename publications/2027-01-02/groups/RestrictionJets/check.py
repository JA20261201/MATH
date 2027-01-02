"""Small jet classification tests over F2, rank four. Standard library only.

A monomial index is a bit mask for its variables T1,...,T4. A polynomial
is a bit vector indexed by monomials. Matrices are tuples of columns.
All ranks and kernels below are computed over F2. We test only the
displayed witness families, not Tor vanishing or the general comparison.
"""
import argparse
from collections import Counter
from itertools import combinations


D = 4
MON = range(1 << D)
VARIABLES = (1, 2, 4, 8)  # monomial indices, not polynomials
T1 = 1 << 1
REST = 14


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def bits(v):
    while v:
        b = v & -v
        yield b.bit_length() - 1
        v ^= b


def subs(mask):
    return tuple(m for m in MON if m & mask == m)


def polynomials(mask, minimum):
    basis = [m for m in subs(mask) if m.bit_count() >= minimum]
    return tuple(sum(1 << basis[i] for i in bits(s))
                 for s in range(1 << len(basis)))


def apply(cols, v):
    out = 0
    for i in bits(v):
        out ^= cols[i]
    return out


def times_monomial(v, m):
    return sum(1 << (i | m) for i in bits(v) if not i & m)


def times(v, w):
    out = 0
    for m in bits(w):
        out ^= times_monomial(v, m)
    return out


def partial(v, z):
    return sum(1 << (m ^ z) for m in bits(v) if m & z)


def reduce_columns(cols):
    """Return a canonical basis of the column space and a kernel basis."""
    rows = {}
    null = []
    for j, value in enumerate(cols):
        coeff = 1 << j
        while value:
            top = value.bit_length() - 1
            if top not in rows:
                rows[top] = value, coeff
                break
            a, b = rows[top]
            value ^= a
            coeff ^= b
        else:
            null.append(coeff)
    pivots = sorted(rows)
    reduced = []
    for top in pivots:
        value = rows[top][0]
        for p, row in zip(pivots, reduced):
            if value >> p & 1:
                value ^= row
        reduced.append(value)
    return tuple(reduced), tuple(null)


def rank(cols):
    return len(reduce_columns(cols)[0])


def make_test(active, h):
    """Represent each ambient monomial on B or on M = B + F2*v.

    B is regular on the active variables, with T1 acting by h. For
    r >= 2, attach v with T1*v = socle(B) and all other Ti*v = 0.
    Inactive variables outside T1 kill both summands.
    """
    basis = subs(active)
    n = len(basis)
    socle = 1 << basis.index(active)
    extra = active.bit_count() >= 2
    v = 1 << n if extra else 0

    def pack(poly):
        return sum(1 << basis.index(m) for m in bits(poly))

    def act(j):
        scalar = h if j == 1 else 1 << j if j & active else 0
        matrix = tuple(pack(times_monomial(scalar, m)) for m in basis)
        if extra:
            matrix += (socle if j == 1 else 0,)
        return matrix

    ops = {j: act(j) for j in VARIABLES}
    for a in ops.values():
        require(not any(apply(a, x) for x in a), "generator square")
        require(apply(a, socle) == 0 and not any(v & x for x in a),
                "not module maps")
        for b in ops.values():
            require(all(apply(a, x) == apply(b, y) for x, y in zip(b, a)),
                    "noncommuting generators")
    matrices = [tuple(1 << i for i in range(n + int(extra)))]
    for m in range(1, 16):
        j = m & -m
        matrices.append(tuple(apply(ops[j], x) for x in matrices[m ^ j]))
    return active.bit_count(), n, v, socle, matrices


def probe(op, test):
    r, n, v, socle, matrices = test
    columns = [0] * (n + int(bool(v)))
    for m in bits(op):
        for i, c in enumerate(matrices[m]):
            columns[i] ^= c
    require(not any(apply(columns, x) for x in columns), "operator square")
    b = columns[:n]
    require(not apply(b, socle), "socle not closed")
    rb = rank(b)
    dim_b = n - 2 * rb
    # k -> B sends 1 to the socle. Compute its image modulo boundaries.
    into_b = rank(b + [socle]) - rb
    if not v:
        return r, dim_b, into_b, None, None
    basis, kernel = reduce_columns(columns)
    require(not any(apply(columns, x) for x in kernel), "not cycles")
    require(not any(x & v for x in columns), "boundary projects nontrivially")
    # M -> k is the v-coordinate. Compute the image of the entire kernel.
    out_of_m = rank(tuple(int(bool(x & v)) for x in kernel))
    dim_m = len(columns) - 2 * len(basis)
    return r, dim_b, into_b, dim_m, out_of_m


def profile(op, tests):
    matrix = tuple(times_monomial(op, m) for m in MON)
    require(not any(apply(matrix, x) for x in matrix), "D squared")
    # Image of the principal ideal (op) in A / J^(s+1).
    ideals = []
    for s in range(5):
        mask = sum(1 << m for m in MON if m.bit_count() <= s)
        ideals.append(reduce_columns(tuple(x & mask for x in matrix))[0])
    probes = [probe(op, test) for test in tests]
    levels = []
    for t in range(4):
        dim_b = tuple(p[1] for p in probes if p[0] <= t)
        into_b = tuple(p[2] for p in probes if p[0] <= t)
        dim_m = tuple(p[3] for p in probes if 2 <= p[0] <= t + 1)
        out_of_m = tuple(p[4] for p in probes if 2 <= p[0] <= t + 1)
        levels.append((dim_b + dim_m, into_b, out_of_m))
    return ideals, levels


def run(negative):
    tests = [make_test(a, h) for a in subs(REST) for h in polynomials(a, 2)]
    normals = {T1 ^ g: profile(T1 ^ g, tests) for g in polynomials(REST, 2)}
    require(len(normals) == 16 and len(tests) == 26, "enumeration size")
    seen = Counter()
    for tail in polynomials(15, 2):
        op = T1 ^ tail
        u = partial(op, 1)
        norm = times(op, u)
        require(times(u, u) == 1 and norm in normals and times(norm, u) == op,
                "normalization")
        require(profile(op, tests) == normals[norm], "unit changed profile")
        seen[norm] += 1
    require(set(seen) == set(normals) and set(seen.values()) == {128},
            "unit fiber")
    split = []
    counts = []
    for t in range(4):
        extra = 0
        for (ia, pa), (ib, pb) in combinations(normals.values(), 2):
            same_dim = pa[t][0] == pb[t][0]
            same_in = pa[t][1] == pb[t][1]
            same_out = pa[t][2] == pb[t][2]
            require(same_dim == (ia[t] == ib[t]), "wrong dimension threshold")
            require(same_in == (ia[t] == ib[t]), "wrong socle threshold")
            require(same_out == (ia[t + 1] == ib[t + 1]), "wrong projection threshold")
            # Source bound t on M -> k; target bound s on k -> B.
            for s in range(4):
                same_joint = same_out and pa[s][1] == pb[s][1]
                jet = max(t + 1, s)
                require(same_joint == (ia[jet] == ib[jet]), "wrong joint threshold")
            extra += int(same_dim and not same_out)
        split.append(extra)
        counts.append(tuple(len(x) for x in next(iter(normals.values()))[1][t]))
    require(any(split), "no separation detected")
    if negative:
        require(not any(split), "EXPECTED REJECTION: equal dimensions do not force equal map ranks")
        raise SystemExit("negative fixture failed to reject")
    print("tangent-T1 operators:", sum(seen.values()), "normal forms:", len(seen),
          "unit variants each:", min(seen.values()))
    print("t=0..3 (dimensions, socle maps, projections):", counts)
    print("unordered distinct normal pairs per t:", len(normals) * (len(normals)-1) // 2)
    print("equal dimensions but different map ranks:", split)
    print("joint source/target bound pairs:", 4 * 4)
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--negative-fixture", action="store_true")
    run(parser.parse_args().negative_fixture)
