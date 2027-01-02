"""Finite comparisons, not a proof of the general statement. Standard library only.

On the maximal locus: A = F2[T0,...,T3]/(T_i^2), M = rad(A)^2.
Off it: T0 acts by zero; T1,...,Tr act on their regular algebra.
Indices here start at 0.
Vectors use a bit per monomial, low block for the constant part and (when
present) high block for the epsilon coefficient in F2[epsilon]/epsilon^2.
Matrices are tuples of columns. All elimination is over F2.
"""
import argparse
from itertools import combinations_with_replacement as multisets


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def bits(n):
    while n:
        b = n & -n
        yield b.bit_length() - 1
        n ^= b


def apply(cols, v):
    z = 0
    for i in bits(v):
        z ^= cols[i]
    return z


def eliminate(cols):
    """Return F2 rank and a kernel basis (column dependencies)."""
    pivots, nulls = {}, []
    for i, v in enumerate(cols):
        w = 1 << i
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v, w
                break
            y, u = pivots[p]
            v ^= y
            w ^= u
        else:
            nulls.append(w)
    return len(pivots), tuple(nulls)


def rank(cols):
    return eliminate(cols)[0]


def variable(basis, i):
    """Multiplication in a monomial subquotient."""
    return tuple(1 << basis.index(x | (1 << i))
                 if not (x >> i) & 1 and (x | (1 << i)) in basis
                 else 0 for x in basis)


def transpose(cols):
    return tuple(sum(((v >> i) & 1) << j for j, v in enumerate(cols))
                 for i in range(len(cols)))


def compose(left, right):
    return tuple(apply(left, v) for v in right)


def add(*ops):
    return tuple(apply(row, (1 << len(row)) - 1) for row in zip(*ops))


def eps(op):
    return tuple(v << N for v in op) + (0,) * N


def extend(op, length):
    return op if length == 1 else op + tuple(v << N for v in op)


D = 4
BASIS = tuple(x for x in range(1 << D) if x.bit_count() >= 2)
N = len(BASIS)
T = tuple(variable(BASIS, i) for i in range(D))
DUAL = tuple(map(transpose, T))


def cycles(ops):
    """Kernel of sum x_i T_i from degree q to q+1 for q=1,2."""
    out = []
    for q in (1, 2):
        src = tuple(multisets(range(D), q))
        dst = tuple(multisets(range(D), q + 1))
        cols = []
        for m in src:
            offsets = [N * dst.index(tuple(sorted(m + (i,)))) for i in range(D)]
            for j in range(N):
                cols.append(sum(op[j] << off for op, off in zip(ops, offsets)))
        nulls = eliminate(cols)[1]
        require(all(not apply(cols, v) for v in nulls), "cycle")
        out.append((src, nulls))
    return tuple(out)


def substitute(data, b):
    """Evaluate vector polynomials at commuting operators b_i."""
    values = []
    for src, nulls in data:
        cols = []
        for m in src:
            op = b[m[0]] if len(m) == 1 else compose(b[m[0]], b[m[1]])
            cols.extend(op[:N])
        values.extend(apply(cols, v) for v in nulls)
    return tuple(values)


def tests(ops, length, residue, tangent):
    t = tuple(extend(op, length) for op in ops)
    unit = tuple(1 << j for j in range(N * length))
    nil = eps(unit[:N]) if length == 2 else (0,) * N
    a = tuple(add(unit if residue >> i & 1 else (0,) * len(unit),
                  nil if tangent >> i & 1 else (0,) * len(unit)) for i in range(D))

    # D' = D + T0 T1 + T2 T3 + epsilon T0 T2, with two decompositions.
    # D'' = D + (1+epsilon) T1 T2. The epsilon terms vanish over F2.
    et = tuple(compose(nil, m) for m in t)
    first = (add(a[0], t[1], et[2]), a[1], add(a[2], t[3]), a[3])
    other = (a[0], add(a[1], t[0]), add(a[2], et[0]), add(a[3], t[2]))
    second = (a[0], add(a[1], t[2], et[2]), a[2], a[3])

    def operator(b):
        return add(*(compose(x, y) for x, y in zip(t, b)))

    ds = tuple(map(operator, (a, first, other, second)))
    require(ds[1] == ds[2], "lift changed operator")
    # Independent formulas for the perturbations.
    want1 = add(ds[0], compose(t[0], t[1]), compose(t[2], t[3]), compose(et[0], t[2]))
    want2 = add(ds[0], compose(t[1], t[2]), compose(et[1], t[2]))
    require(ds[1] == want1 and ds[3] == want2, "nonlinear operator")
    return tuple(zip(ds, (a, first, other, second)))


def graph(data, cases, length):
    """Check the homology graph of all four evaluations at once."""
    size = N * length
    h = 3 * length
    vals = []
    boundaries = []
    for j, (d, b) in enumerate(cases):
        v = substitute(data, b)
        require(not any(compose(d, d)), "not square zero")
        residue_cols = tuple(x & ((1 << N) - 1) for x in d[:N])
        require(rank(d) == 4 * length and rank(residue_cols) == 4, "operator rank")
        require(not any(compose(d, v)), "image not closed")
        multiples = v if length == 1 else v + tuple(x << N & ((1 << size) - 1) for x in v)
        require(rank(d + multiples) == rank(d) + h, "not onto homology")
        boundaries.extend(x << (j * size) for x in d)
        vals.append(v)
    # Each projection is onto; the simultaneous image has dimension h
    # modulo the direct sum of the four boundary spaces, so each is an iso.
    joint = tuple(sum(x << (j * size) for j, x in enumerate(row)) for row in zip(*vals))
    if length == 2:
        mask = sum(((1 << N) - 1) << (j * size) for j in range(len(vals)))
        joint += tuple((x & mask) << N for x in joint)
    require(rank(boundaries + list(joint)) == rank(boundaries) + h, "graph dimension")
    diff = tuple(x ^ y for x, y in zip(vals[1], vals[2]))
    require(rank(cases[1][0] + diff) == rank(cases[1][0]), "lift dependence")
    return vals, int(any(diff)), int(any(compose(cases[1][0], vals[0])))


def pairing(zs, ws):
    """R-valued pairing: pair of binary matrices, packed by columns."""
    mask = (1 << N) - 1
    c, e = [], []
    for z in zs:
        v = w = 0
        for i, y in enumerate(ws):
            v |= ((z & y & mask).bit_count() & 1) << i
            w |= ((((z >> N) & y) ^ (z & (y >> N))).bit_count() & 1) << i
        c.append(v)
        e.append(w)
    return tuple(c), tuple(e)


def staircase(r, start, perturb):
    """Apply the folded operator to the product representative indexed by I.

    Work only with active variables i=1,...,r. The bit at i-1 encodes i.
    Term (t,e) means T_t epsilon_e. An additional coordinate in the
    output encodes x_i by i and the constant monomial by 0.
    """
    full = (1 << r) - 1
    fixed = full ^ start
    # Expand product_{i in I}(1 + T_i epsilon_i) product_{i not in I} T_i.
    terms = [(fixed | e, e) for e in range(full + 1) if e & start == e]
    out = set()
    for t, e in terms:
        # Multiplication by sum x_i T_i.
        for i in bits(full ^ t):
            out.symmetric_difference_update(((t | (1 << i), e, i + 1),))
        # Contraction with sum x_i e_i.
        for i in bits(e):
            out.symmetric_difference_update(((t, e ^ (1 << i), i + 1),))
        # Optional product e_1 ... e_r of all contractions.
        if perturb and e == full:
            out.symmetric_difference_update(((t, 0, 0),))
    want = {(full, 0, 0)} if perturb and start == full else set()
    require(out == want, "folded operator residual")


def off_locus(r):
    # T0 = 0, D' = T0 + T1 ... Tr. Compute the two homologies directly.
    n = 1 << r
    zero = (0,) * n
    product = tuple(1 << i for i in range(n))
    for i in range(r):
        product = compose(variable(range(n), i), product)
    require(not any(compose(product, product)), "off-locus square")
    dims = tuple(n - 2 * rank(d) for d in (zero, add(zero, product)))
    require(dims == (n, n - 2), "off-locus dimensions")
    for start in range(n):
        for perturb in (False, True):
            staircase(r, start, perturb)
    return dims


def run(negative):
    off = tuple(off_locus(r) for r in range(2, 6))
    if negative:
        require(all(a == b for a, b in off), "EXPECTED REJECTION: off-locus dimensions differ")
        raise SystemExit("negative fixture failed to reject")
    p, q = cycles(T), cycles(DUAL)
    print("degree 1,2 cycle dimensions:", tuple(len(a) for _, a in p),
          "dual:", tuple(len(a) for _, a in q))
    for length in (1, 2):
        count = changed = moved = entries = 0
        for residue in range(1, 1 << D):
            for tangent in range(1 << (D * (length - 1))):
                sides = [graph(data, tests(ops, length, residue, tangent), length)
                         for data, ops in ((p, T), (q, DUAL))]
                (zs, c, m), (ws, f, g) = sides
                changed += c + f
                moved += m + g
                linear = pairing(zs[0], ws[0])
                # Rank three modulo epsilon detects a perfect pairing
                # between these free rank-three homologies.
                require(rank(linear[0]) == 3, "degenerate pairing")
                for j in (1, 2, 3):
                    require(pairing(zs[j], ws[j]) == linear, "pairing changed")
                    entries += len(zs[j]) * len(ws[j])
                count += 1
        require(changed and moved, "vacuous change-of-lift or cycle check")
        print("length", length, "directions", count, "joint graphs", 2 * count,
              "paired entries compared", entries, "raw lift changes", changed,
              "sides with a linear cycle leaving kernel", moved)
    print("r=2..5 off-locus homology dimensions:", off)
    print("folded operator checks", 2 * sum(a for a, _ in off), "nonzero final residuals", len(off))
    print("PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--negative-fixture", action="store_true")
    run(parser.parse_args().negative_fixture)
