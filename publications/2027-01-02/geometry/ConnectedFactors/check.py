"""Finite connected-sum checks over F_2; no third-party dependencies.

Work in maximal ideals. Adjoining the common scalar unit is implicit.
Integers are bit vectors; XOR is addition. All products are bilinear.
"""

from itertools import product
import sys


def check(ok, message):
    if not ok:
        raise ValueError(message)


def span(generators):
    vectors = {0}
    for x in generators:
        vectors |= {v ^ x for v in vectors}
    return vectors


def multiplication(basis, entries):
    """Entries are the nonzero unordered basis products."""
    matrix = {}
    for x, y, z in entries:
        check((x, y) not in matrix, "duplicate product")
        matrix[x, y] = matrix[y, x] = z

    def mul(a, b):
        result = 0
        for x in basis:
            if a & x:
                for y in basis:
                    if b & y:
                        result ^= matrix.get((x, y), 0)
        return result

    return mul


def orth(mul, vectors, tests):
    return {a for a in vectors if all(mul(a, b) == 0 for b in tests)}


def radical(mul, basis, soc, powers):
    """Check closure, associativity, socle, and exact successive ideal powers."""
    vectors = span(basis)
    check(len(vectors) == 1 << len(basis), "dependent basis")
    check(all(mul(x, y) in vectors for x, y in product(basis, repeat=2)),
          "not closed")
    check(all(mul(mul(x, y), z) == mul(x, mul(y, z))
              for x, y, z in product(basis, repeat=3)), "nonassociative")
    check(orth(mul, vectors, basis) == {0, soc}, "wrong socle")
    current = basis
    for expected in powers:
        check(span(mul(x, y) for x in basis for y in current) == span(expected),
              "wrong ideal power")
        current = expected
    return vectors


def check_quadratics():
    # I_3: all three basis lines square to s. In the second basis the
    # last two vectors span H, the radical modulo socle of F_2[u,v]/(u^2,v^2).
    s = 8
    dot = multiplication((1, 2, 4, s), [(x, x, s) for x in (1, 2, 4)])
    radical(dot, (1, 2, 4, s), s, [(s,), ()])
    h = (0b110, 0b011)
    change = (0b111,) + h
    check(len(span(change)) == 8, "singular quadratic basis")
    gram = tuple(tuple(dot(x, y) for y in change) for x in change)
    check(gram == ((s, 0, 0), (0, 0, s), (0, s, 0)), "not a line plus H")
    # A nontrivial orthogonal split in dimension <=3 requires a
    # nondegenerate line. H has none; a line itself cannot split.
    check(all(dot(x, x) == 0 for x in span(h)), "H not alternating")
    lengths = []
    for x in range(1, 8):
        if dot(x, x):
            plane = orth(dot, range(8), (x,))
            lengths.append(3 if any(dot(y, y) for y in plane) else 2)
    check(sorted(lengths) == [2, 3, 3, 3], "quadratic peeling counts")


X = (1, 2, 4)           # x, y, z
D = (8, 16, 32)         # yz, zx, xy
S = 64                  # xyz


def ambient(alt):
    # Start with F_2[x,y,z]/(x^2,y^2,z^2), and adjoin either
    # a line w with w^2=S or a plane u,v with uv=S and u^2=v^2=0.
    q = (128, 256) if alt else (128,)
    basis = X + D + (S,) + q
    entries = [(X[i], D[i], S) for i in range(3)]
    entries += [(X[i], X[j], D[3 - i - j]) for i in range(3) for j in range(i)]
    entries.append((q[0], q[-1], S))
    mul = multiplication(basis, entries)
    vectors = radical(mul, basis, S, [D + (S,), (S,), ()])
    check(orth(mul, vectors, D + (S,)) == span(q + D + (S,)),
          "annihilator of the square")
    return q, mul, vectors


def check_cores(alt, broken):
    q, mul, vectors = ambient(alt)
    found = set()
    profiles = []
    # Every lift of the fixed quotient basis in (0:m^2) modulo socle.
    for shifts in product(range(8), repeat=len(q)):
        lifted = tuple(w ^ (d << 3) for w, d in zip(q, shifts))
        small = radical(mul, lifted + (S,), S, [(S,), ()])
        check(all(mul(a, b) == mul(c, d)
                  for a, c in zip(lifted, q) for b, d in zip(lifted, q)),
              "wrong quadratic form")
        core = orth(mul, vectors, lifted)
        check(small & core == {0, S} and len(small) * len(core) == 2 * len(vectors),
              "not a connected sum")
        found.add(frozenset(core))

        # Solve for graph corrections by exhaustive orthogonality. Then
        # shear by degree-two terms to cancel off-diagonal socle entries.
        raw = []
        for x in X:
            candidates = [x ^ w for w in span(q) if (x ^ w) in core]
            check(len(candidates) == 1, "missing or ambiguous correction")
            raw.append(candidates[0])
        generators = raw.copy()
        for i in range(3):
            for j in range(i):
                if mul(raw[i], raw[j]) != D[3 - i - j]:
                    generators[i] ^= D[j]
        if not alt and shifts == (1,):
            check(generators == [X[0] ^ q[0], X[1], X[2]], "x+w witness")
            if broken:
                generators[0] = X[0]  # omit w; x(w+yz)=xyz
        g = tuple(generators)
        check(span(g + D + (S,)) == core, "proposed generators miss the orthogonal core")
        radical(mul, g + D + (S,), S, [D + (S,), (S,), ()])
        diagonal = 0 if alt else shifts[0]
        for i, j in product(range(3), repeat=2):
            square = S if diagonal & (1 << i) else 0
            expected = square if i == j else D[3 - i - j]
            check(mul(g[i], g[j]) == expected, "wrong core product")
            check(mul(g[i], D[j]) == (S if i == j else 0), "wrong dual products")

        # A 1+2 orthogonal splitting of the tangent space would give a
        # nonzero multiplier killing a plane modulo m^3. Every rank is 2.
        for a in span(g) - {0}:
            check(len(span(mul(a, x) & ~S for x in g)) == 4, "rank below or above 2")
        profiles.append(sum(bool(mul(a, a)) for a in core))
    count = 64 if alt else 8
    check(len(found) == count, "distinct core count")
    check(sorted(profiles) == ([0] * 64 if alt else [0] + [64] * 7),
          "wrong nonzero-square counts")
    return len(found)


def rank2(rows):
    """Gaussian elimination on rows encoded as bit vectors."""
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def coefficients4(a, b):
    """Multiply in F_4 = F_2[t]/(t^2+t+1)."""
    result = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return result ^ 7 if result & 4 else result


def rank4(matrix):
    rows = [list(row) for row in matrix]
    r = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[r] = rows[r], rows[i]
        scalar = next(a for a in (1, 2, 3) if coefficients4(a, rows[r][j]) == 1)
        rows[r] = [coefficients4(scalar, x) for x in rows[r]]
        for i in range(r + 1, len(rows)):
            rows[i] = [x ^ coefficients4(rows[i][j], y)
                       for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def check_cubic():
    # U = Z + T_1 + T_2 + T_3. The tensor is symmetric; the three
    # (z,p_i,q_i) entries restrict to r, s, r+s on Z respectively.
    basis = range(8)
    ones = set()
    for i, zs in enumerate(((0,), (1,), (0, 1))):
        p, q = 2 + 2 * i, 3 + 2 * i
        ones.update((z, p, q) for z in zs)
        ones.update(((p, p, p), (q, q, q)))

    def c(i, j, k):
        return int(tuple(sorted((i, j, k))) in ones)

    def f(a, b, d):
        return sum(c(i, j, k) for i, j, k in product(basis, repeat=3)
                   if (a >> i) & (b >> j) & (d >> k) & 1) % 2

    # The 64 contractions c(-, e_j, e_k) span U*. Also compute
    # exactly the vectors with zero square contraction.
    check(rank2(sum(c(i, j, k) << i for i in basis)
                for j, k in product(basis, repeat=2)) == 8, "degenerate cubic")
    Z = {a for a in range(256)
         if all(f(a, a, 1 << k) == 0 for k in basis)}
    check(Z == {0, 1, 2, 3}, "incorrect square-null plane")

    # Each nonzero binary point in the plane contracts to a form
    # of rank four; their common radical is exactly that plane.
    contractions = [[sum(f(z, 1 << j, 1 << k) << k for k in basis)
                     for j in basis] for z in (1, 2, 3)]
    check(all(rank2(m) == 4 for m in contractions), "incorrect exceptional rank")
    all_rows = [row for m in contractions for row in m]
    common_radical = {v for v in range(256)
                      if all((row & v).bit_count() % 2 == 0 for row in all_rows)}
    check(common_radical == Z, "incorrect common contraction radical")

    # Extend the coefficient field to F_4 and inspect all five projective
    # points. Off the exceptional directions, ranks rise to six.
    projective = [(1, s) for s in range(4)] + [(0, 1)]
    ranks = [rank4([[coefficients4(r, c(0, j, k))
                     ^ coefficients4(s, c(1, j, k))
                     for j in basis] for k in basis]) for r, s in projective]
    check(ranks == [4, 4, 6, 6, 4], "incorrect F4 ranks")

    # Center equations: migration across any pair of slots.
    # Unknown A_ij represents row i, column j (64 binary coefficients).
    eqs = []
    identity = sum(1 << (8 * i + i) for i in basis)
    for x, y, z in product(basis, repeat=3):
        row = 0
        for i in basis:
            row ^= c(i, y, z) << (8 * i + x)
            row ^= c(x, i, z) << (8 * i + y)
        eqs.append(row)
    check(all((row & identity).bit_count() % 2 == 0 for row in eqs),
          "migration excludes identity")
    check(rank2(eqs) == 63, "unexpected migrating center dimension")
    print("PASS cubic: zero radical; square-null plane equals common contraction radical")
    print("PASS F4 plane: 3 projective ranks equal 4; 2 projective ranks equal 6")
    print("PASS cubic center: 512 migration equations in 64 variables have rank 63")


def check_mixed_characteristic():
    # Compute in C3 = (Z/8)[w]/(w^2+w+1), with Cn residues represented
    # by coefficient pairs. The connected sum is the equal-residue
    # subring of C3^3 modulo the two socle identifications
    # 4_1 = w^2 4_2 = w^2 4_3.
    zero = (0, 0)
    one, w = (1, 0), (0, 1)

    def add(a, b):
        return ((a[0] + b[0]) % 8, (a[1] + b[1]) % 8)

    def mul(a, b):
        x, y = a
        u, v = b
        return ((x * u - y * v) % 8, (x * v + y * u - y * v) % 8)

    w2 = mul(w, w)

    def normal(xs):
        # Move the highest bits of factors 2 and 3 to factor 1.
        # 4_i = w 4_1 for i=2,3.
        a, b, c = xs
        tail = [(x[0] & 4, x[1] & 4) for x in (b, c)]
        a = add(a, mul(w, add(*tail)))
        return (a, (b[0] % 4, b[1] % 4), (c[0] % 4, c[1] % 4))

    def plus(a, b):
        return normal(tuple(add(x, y) for x, y in zip(a, b)))

    def times(a, b):
        return normal(tuple(mul(x, y) for x, y in zip(a, b)))

    def scale(a, v):
        return normal(tuple(mul(a, x) for x in v))

    O = (zero,) * 3
    e = ((((2, 0), zero, zero)),
         ((zero, (2, 0), zero)),
         ((zero, zero, (2, 0))))
    e = tuple(normal(x) for x in e)
    delta = ((4, 0), zero, zero)
    coeffs = tuple(product(range(8), repeat=2))
    reps = tuple(product(range(4), repeat=2))

    def residue(a):
        return tuple(x % 2 for x in a)

    ring = {(a, b, c) for a, b, c in product(coeffs, reps, reps)
            if residue(a) == residue(b) == residue(c)}
    m = {a for a in ring if residue(a[0]) == zero}
    S = {scale(c, delta) for c in coeffs}
    check(len(ring) == 1024 and len(m) == 256 and len(S) == 4,
          "wrong mixed characteristic quotient size")

    # Verify actual canonical products in the quotient, not just their
    # reduction as an abstract F4 bilinear form.
    check(times(e[0], e[0]) == delta, "wrong first socle")
    check(times(e[1], e[1]) == times(e[2], e[2]) == scale(w, delta),
          "wrong twisted socle")
    check(all(times(e[i], e[j]) == O for i, j in product(range(3), repeat=2)
              if i != j), "wrong original crossed products")
    check({a for a in m if all(times(a, ei) == O for ei in e)} == S,
          "wrong mixed characteristic socle")
    d = plus(e[0], plus(e[1], e[2]))
    h = scale(w2, plus(e[1], e[2]))
    z = plus(scale(w2, e[0]), e[1])
    gram = tuple(tuple(times(a, b) for b in (d, h, z)) for a in (d, h, z))
    check(gram == ((delta, O, delta), (O, O, delta), (delta, delta, O)),
          "wrong mixed characteristic basis Gram")

    def line(v):
        return {scale(c, v) for c in coeffs}

    def sumsets(a, b):
        return {plus(x, y) for x, y in product(a, b)}

    # The Gram is invertible on the radical modulo S. Verify span
    # there directly: d,h,z generate m/S as an F4-vector space.
    check(sumsets(sumsets(line(d), line(h)), sumsets(line(z), S)) == m,
          "mixed characteristic basis not spanning")
    l = plus(d, h)
    JL = line(l)
    JH = sumsets(line(h), line(z))
    check(len(JL) == 16 and len(JH) == 64, "wrong factor radical sizes")
    check(JL & JH == S and sumsets(JL, JH) == m, "not a mixed characteristic sum")
    check(all(times(x, y) == O for x, y in product(JL, JH)),
          "mixed characteristic cross multiplication")
    check(times(l, l) == scale((2, 0), l) == delta
          and scale((2, 0), h) == O
          and scale((2, 0), z) == delta, "wrong additive torsion")
    # Identify m_L = (2) in C3, and m_H=(2,t) in C2[t]/(t^2).
    # C3 acts on both. Check all elements of m_H against its
    # explicit nonunital multiplication table by the map
    # 2a+bt -> a*h+b*z (a mod 2, b mod 4).
    h_table = {(a, b): plus(scale(a, h), scale(b, z))
               for a, b in product(tuple(product(range(2), repeat=2)), reps)}
    check(len(set(h_table.values())) == 64 and set(h_table.values()) == JH,
          "H radical map not bijective")
    for (a, b), (c, f) in product(h_table, repeat=2):
        add_a = residue(add(a, c))
        add_b = tuple(x % 4 for x in add(b, f))
        mul_b = tuple(2 * (x % 2) for x in add(mul(a, f), mul(b, c)))
        check(plus(h_table[a, b], h_table[c, f]) == h_table[add_a, add_b],
              "H addition mismatch")
        check(times(h_table[a, b], h_table[c, f]) == h_table[zero, mul_b],
              "H multiplication mismatch")
    check(all(times(x, x) == O for x in JH), "H form is not alternating")
    print("PASS mixed characteristic: 1024 classes; d,h,z span with prescribed Gram")
    print("PASS mixed characteristic: orthogonal radicals of sizes 16 and 64; H table matched")


def check_equal_count():
    O, sigma = (0,) * 4, (0, 0, 0, 2)
    unit, y, z, yz = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
    e = (2, 0, 0, 0)

    def add(x, y):
        return tuple((a + b) % 4 for a, b in zip(x, y))

    def mul(x, y, twist):
        # B_a = (Z/4)[y,z]/(y^2-a*2yz,z^2-a*2yz).
        a, b, c, d = x
        f, g, h, i = y
        return (a * f % 4, (a * g + b * f) % 4, (a * h + c * f) % 4,
                (a * i + d * f + b * h + c * g + 2 * twist * (b * g + c * h)) % 4)

    m = set(product((0, 2), range(4), range(4), range(4)))
    m2 = set(product((0,), (0, 2), (0, 2), range(4)))
    tangent = tuple(product((0, 2), (0, 1), (0, 1), (0,)))

    def addspan(vectors):
        result = {O}
        for v in vectors:
            if v not in result:
                result = {add(a, tuple(i * b % 4 for b in v))
                          for a, i in product(result, range(4))}
        return result

    for a in (0, 1):
        # Test the table on all basis triples, then compute ideal powers.
        check(all(mul(mul(x, y0, a), z0, a) == mul(x, mul(y0, z0, a), a)
                  for x, y0, z0 in product((unit, y, z, yz), repeat=3)),
              "B_a table not associative")
        check(addspan(mul(x, y0, a) for x, y0 in product(m, (e, y, z))) == m2,
              "B_a wrong square")
        check(addspan(mul(x, y0, a) for x, y0 in product(m2, (e, y, z))) == {O, sigma}
              and all(mul(sigma, x, a) == O for x in m), "B_a wrong cube")
        check({x for x in m if all(mul(x, g, a) == O for g in (e, y, z))}
              == {O, sigma}, "B_a wrong socle")
        check(sumsets_local(m2, tangent, add) == m, "B_a tangent representatives")
        nonzero_squares = sum(mul(t, t, a) != O for t in tangent)
        check(nonzero_squares == (2 if a == 0 else 6), "B_a square profile")
        check(all(mul(add(t, v), add(t, v), a) == mul(t, t, a)
                  for t, v in product(tangent, m2)), "B_a square not class-invariant")
        for t in set(tangent) - {O}:
            rows = []
            for g in (e, y, z):
                v = mul(t, g, a)
                check(v in m2, "B_a wrong tangent product")
                rows.append(v[1] // 2 + 2 * (v[2] // 2) + 4 * (v[3] % 2))
            check(rank2(rows) == 2, "B_a tangent multiplication rank")

    # Direct arithmetic in B0 # Z/8, identifying sigma = 4:
    # every quotient class has a representative (b,l) with 0<=l<4.
    def normal(b, l):
        l %= 8
        return (add(b, sigma) if l & 4 else b, l % 4)

    def plus(x, y0):
        return normal(add(x[0], y0[0]), x[1] + y0[1])

    def times(x, y0):
        return normal(mul(x[0], y0[0], 0), x[1] * y0[1])

    null, soc = (O, 0), (sigma, 0)
    ep, u = (e, 0), (O, 2)
    d = plus(ep, u)
    up = plus(u, (mul(e, add(y, z), 0), 0))
    yp, zp = plus((y, 0), u), plus((z, 0), u)
    yz_p = times(yp, zp)
    check(times(up, up) == times(d, up) == times(d, d) == soc,
          "equal-count L square or scalar compatibility")
    check(times(up, yp) == times(up, zp) == null, "equal-count cross products")
    check(times(yp, yp) == times(zp, zp) == times(d, yz_p) == soc,
          "equal-count B1 relations")

    # Enumerate all 128 elements of m_B1 and their images under
    # 2 -> d-u', y -> y', z -> z', yz -> y'z'.
    def multiple(v, n):
        result = null
        for _ in range(n):
            result = plus(result, v)
        return result

    ep1 = plus(d, multiple(up, 3))
    images = {}
    for x in m:
        a, b, c, f = x
        images[x] = plus(plus(multiple(ep1, a // 2), multiple(yp, b)),
                         plus(multiple(zp, c), multiple(yz_p, f)))
    JB = set(images.values())
    JL = {multiple(up, n) for n in range(4)}
    ambient_m = {(x, i) for x, i in product(m, (0, 2))}
    check(len(JB) == 128 and len(JL) == 4 and images[sigma] == soc,
          "equal-count factor sizes or identified socle")
    check(JB & JL == {null, soc} and sumsets_local(JB, JL, plus) == ambient_m,
          "equal-count no second connected sum")
    check(all(times(x, y0) == null for x, y0 in product(JB, JL)),
          "equal-count nonzero mixed product")
    for x, y0 in product(m, repeat=2):
        check(plus(images[x], images[y0]) == images[add(x, y0)],
              "equal-count B1 addition mismatch")
        check(times(images[x], images[y0]) == images[mul(x, y0, 1)],
              "equal-count B1 multiplication mismatch")
    print("PASS equal count: B0/B1 tangent square counts 2/8 and 6/8; all 14 ranks equal 2")
    print("PASS equal count: second orthogonal sum and all 16384 B1 radical pairs checked")


def sumsets_local(a, b, plus):
    return {plus(x, y) for x, y in product(a, b)}


def main(args):
    if args not in ([], ["--negative-control"]):
        raise SystemExit("usage: check.py [--negative-control]")
    check_quadratics()
    lines = check_cores(False, bool(args))
    planes = check_cores(True, False)
    print("PASS F2: I3 = line + H; indecomposable factor counts 3 and 2")
    print(f"PASS line: {lines} lifts; nonzero squares on 0/128 once, 64/128 seven times")
    print(f"PASS H: {planes} lifts; all cores have the square-zero-generator table")
    print(f"PASS core multiplication modulo the cube: {7 * (lines + planes)} ranks equal 2")
    check_cubic()
    check_mixed_characteristic()
    check_equal_count()


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ValueError as error:
        sys.exit(f"FAIL: {error}")
