"""C321: finite naturality check over F_2, stdlib only (Python >= 3.10).

Run: python3 -I -B check.py, optionally with -O before check.py.
With --negative-fixture the intentionally weakened prediction must fail.
Only projected values on a finite diagram are tested. This is not a check
of Tor bounds, extension from these diagrams to the category, or the proof.

Coordinates in A use monomials in Y1,Y2,Y3 and D=T+h (bit masks 1,2,4,8).
Bit b of a polynomial is the coefficient of monomial b. Matrices are
tuples of columns, each column encoded by the bits of its nonzero rows.
"""
import sys

U = range(8)
D = 8


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def apply(matrix, x):
    z = 0
    for i in bits(x):
        z ^= matrix[i]
    return z


def compose(g, f):
    return tuple(apply(g, x) for x in f)


def eliminate(pivots, x, tag=0):
    # Each pivot is a pair of equally transformed vector and label.
    while x and (i := x.bit_length() - 1) in pivots:
        v, c = pivots[i]
        x ^= v
        tag ^= c
    return x, tag


def dependencies(columns):
    pivots = {}
    for i, col in enumerate(columns):
        x, tag = eliminate(pivots, col, 1 << i)
        if not x:
            yield tag
        else:
            pivots[x.bit_length() - 1] = (x, tag)


class Homology:
    def __init__(self, matrix):
        require(not any(compose(matrix, matrix)), "differential not square-zero")
        self.pivots = {}
        self.lifts = []
        # First span the boundaries with zero labels, then extend to the
        # cycles. A new cycle contributes its own quotient coordinate.
        for x in matrix:
            v, _ = eliminate(self.pivots, x)
            if v:
                self.pivots[v.bit_length() - 1] = (v, 0)
        rank = len(self.pivots)
        for x in dependencies(matrix):
            v, tag = eliminate(self.pivots, x)
            if v:
                self.pivots[v.bit_length() - 1] = (v, tag ^ (1 << len(self.lifts)))
                self.lifts.append(x)
        self.dim = len(self.lifts)
        require(self.dim + 2 * rank == len(matrix), "bad homology dimension")
        for i, x in enumerate(self.lifts):
            require(not apply(matrix, x) and self.cls(x) == 1 << i, "bad lift")

    def cls(self, x):
        v, tag = eliminate(self.pivots, x)
        require(not v, "not a cycle")
        return tag


def encode(basis, x):
    return sum(((x >> m) & 1) << i for i, m in enumerate(basis))


def mul(basis, poly):
    # Compute the action on a monomial ideal or its quotient. In the
    # latter case discarded monomials represent zero.
    return tuple(encode(basis, sum(1 << (a | b) for b in bits(poly) if not a & b))
                 for a in basis)


def diagram(t, h):
    w = tuple(m for m in U if m.bit_count() <= t)
    ideal = tuple(m for m in U if m not in w) + tuple(D | m for m in U)
    bases = {'W': w, 'I': ideal, 'k': (0,)}
    generators = (h ^ (1 << D), 2, 4, 16)  # T, Y1, Y2, Y3
    ops = {o: tuple(mul(b, g) for g in generators) for o, b in bases.items()}
    arrows = [(o, o, f) for o in ('W', 'I') for f in ops[o]]
    arrows.append(('W', 'k', tuple(int(x == 0) for x in w)))
    arrows.append(('I', 'W', tuple(encode(w, 1 << (x ^ D)) if x & D else 0
                                   for x in ideal)))
    coeff = [('I', 'k', tuple(int(x == m) for x in ideal))
             for m in U if m.bit_count() == t + 1]
    for a, b, f in arrows + coeff:
        for p, q in zip(ops[a], ops[b]):
            require(compose(f, p) == compose(q, f), "arrow is not A-linear")
    return bases, ops, arrows, coeff


def homologies(bases, ops, b):
    # Form T+b from the actual generator matrices, separately for each b.
    result = {}
    for o, basis in bases.items():
        d = list(ops[o][0])
        for monomial in bits(b):
            for col in range(len(basis)):
                v = 1 << col
                for i in bits(monomial):
                    v = apply(ops[o][1 + i], v)
                d[col] ^= v
        result[o] = Homology(d)
    return result


def induced(H, a, b, f):
    return tuple(H[b].cls(apply(f, x)) for x in H[a].lifts)


def values(left, right, arrows, coeff):
    # Solve all linear equations G(f) eta_a = eta_b F(f) simultaneously.
    # Each matrix entry of eta is represented by a distinct variable bit.
    n = 0
    eta = {}
    for o in left:
        eta[o] = []
        for _ in range(left[o].dim):
            eta[o].append(tuple(1 << (n + r) for r in range(right[o].dim)))
            n += right[o].dim

    one = left['W'].cls(1)
    evaluation = [0] * right['W'].dim
    for c in bits(one):
        for r, var in enumerate(eta['W'][c]):
            evaluation[r] ^= var

    pivots = {}
    for stage in (arrows, coeff):
        for a, b, f in stage:
            F = induced(left, a, b, f)
            G = induced(right, a, b, f)
            for c, fc in enumerate(F):
                rows = [0] * right[b].dim
                for k, gk in enumerate(G):
                    for r in bits(gk):
                        rows[r] ^= eta[a][c][k]
                for k in bits(fc):
                    for r, var in enumerate(eta[b][k]):
                        rows[r] ^= var
                for row in rows:
                    v, _ = eliminate(pivots, row)
                    if v:
                        pivots[v.bit_length() - 1] = (v, 0)

        # Evaluation modulo the row space gives coordinate functionals
        # restricted to the solution space. Each free bit contributes a
        # column to their joint image. Enumerate only this small image.
        reduced = evaluation.copy()
        for i in sorted(pivots, reverse=True):
            for r, v in enumerate(reduced):
                if v & (1 << i):
                    reduced[r] ^= pivots[i][0]
        image = {0}
        for c in range(n):
            column = sum(((v >> c) & 1) << r for r, v in enumerate(reduced))
            if column:
                image |= {x ^ column for x in image}
        yield image, n - len(pivots)


def prediction(t, w, delta, target):
    # Independent polynomial enumeration. Work in U, NOT W: keep the
    # degree t+1 obstruction before passing to the homology quotient.
    products, weak, strong = set(), set(), set()
    for x in range(1 << len(w)):
        product = 0
        for i in bits(x):
            for m in bits(delta):
                if w[i] & m == 0:
                    product ^= 1 << (w[i] + m)
        products.add(encode(w, product))
        order = min((m.bit_count() for m in bits(product)), default=10)
        if order >= t + 1:
            weak.add(x)
            if order >= t + 2:
                strong.add(x)
    # Cross-check the matrix quotient against the directly enumerated
    # ideal delta W: it must be exactly the kernel of the class map.
    classes = {x: target.cls(x) for x in weak}
    require({x for x in weak if not classes[x]} == products, "wrong boundaries")
    require(products <= strong, "prediction not invariant modulo boundaries")
    require(len(set(classes.values())) == 1 << target.dim, "missing quotient class")
    return set(classes.values()), {classes[x] for x in strong}


def main(negative):
    polys = [x for x in range(256) if all(m.bit_count() >= 2 for m in bits(x))]
    require(len(polys) == 16, "wrong polynomial coverage")
    count = strict = extra = 0
    for t in range(4):
        hist, dropped = {}, 0
        for h in polys:
            bases, ops, arrows, coeff = diagram(t, h)
            hom = {b: homologies(bases, ops, b) for b in polys}
            for j in polys:
                (before, _), (observed, dim) = values(hom[h], hom[j], arrows, coeff)
                weak, strong = prediction(t, bases['W'], h ^ j, hom[j]['W'])
                case = f"t={t} h={h:#04x} j={j:#04x}"
                require(before == weak, "without coefficient arrows: " + case)
                require(observed == strong, "projected values mismatch: " + case)
                if negative and observed != weak:
                    raise SystemExit(f"EXPECTED REJECTION: {case} "
                                     f"observed={len(observed)} weakened={len(weak)}")
                degree = len(observed).bit_length() - 1
                require(1 << degree == len(observed), "nonlinear image")
                require(degree <= dim, "bad projection")
                extra += int(degree < dim)
                hist[degree] = hist.get(degree, 0) + 1
                dropped += int(weak != observed)
                count += 1
        strict += dropped
        print(f"t={t} diagrams={sum(hist.values())} projected_dim={dict(sorted(hist.items()))} "
              f"strict_drop={dropped}")
    require(count == 1024 and strict > 0, "missing coverage or strict example")
    require(not negative, "negative fixture did not fire")
    print(f"PASS F2 n=3 d=4 diagrams={count} strict_drop={strict} "
          f"noninjective_evaluations={extra}")


if __name__ == '__main__':
    require(sys.argv[1:] in ([], ['--negative-fixture']), "bad arguments")
    main(bool(sys.argv[1:]))
