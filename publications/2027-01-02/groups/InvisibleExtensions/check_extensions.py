"""Small exact restriction diagrams for labelled C2^3 in characteristic two.

Python 3 standard library.  Bit i is coordinate i over F2.  This computes
the pushouts, cochains, local maps and negative-degree cap products, not
a count inferred from the extension parameters.  Only finite samples.
"""
from functools import cache
from itertools import combinations
import sys


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def apply(cols, x):
    y = 0
    for i in bits(x):
        y ^= cols[i]
    return y


def insert(piv, x, tag=0):
    """Add column with a witness. A dependency returns its reduced tag."""
    while x:
        i = x.bit_length() - 1
        if i not in piv:
            piv[i] = x, tag
            return None
        y, t = piv[i]
        x ^= y
        tag ^= t
    return tag


def coords(piv, x):
    tag = 0
    while x:
        y, t = piv[x.bit_length() - 1]
        x ^= y
        tag ^= t
    return tag


def rank(columns):
    piv = {}
    for z in columns:
        insert(piv, z)
    return len(piv)


def kernel(columns):
    piv = {}
    for j, z in enumerate(columns):
        dep = insert(piv, z, 1 << j)
        if dep is not None:
            yield dep


@cache
def mons(n):
    return [(i, j, n-i-j) for i in range(n+1) for j in range(n+1-i)]


def move(p, i, sign=1):
    q = list(p)
    q[i] += sign
    return tuple(q)


def extension(xi):
    # Ambient k + (A tensor S_2), first coordinate the added trivial k.
    # Relations (xi_i * aug(a), sum_j T_j a tensor x_i x_j), i=0,1,2.
    # This is the pushout of im(A^3 -> A^6) via the augmentation functional.
    # The previous image A -> A^3 is contained in its kernel.
    piv = {}
    for i in range(3):
        for a in range(8):
            z = (xi >> i) & 1 if not a else 0
            for j in range(3):
                if (a & (1 << j)) == 0:
                    p = move(move((0, 0, 0), i), j)
                    z ^= 1 << (1 + 8*mons(2).index(p) + a + (1 << j))
            insert(piv, z)
    # Project onto free (nonpivot) coordinates, smallest bits first.
    proj, free = [], []
    for j in range(49):
        if j in piv:
            proj.append(apply(proj, piv[j][0] ^ (1 << j)))
        else:
            proj.append(1 << len(free))
            free.append(j)
    require(len(free) == 32 and free[0] == 0, "pushout dimension")
    # A labels are square-free monomial masks.  Action on the k summand
    # is zero for positive monomials.
    action = [tuple(1 << i for i in range(32))]
    for b in range(1, 8):
        col = [0 if j == 0 or (j-1) & b else proj[j+b] for j in range(49)]
        require(all(not apply(col, x) for x, _ in piv.values()), "relation")
        action.append(tuple(col[j] for j in free))
    for a in range(8):
        for b in range(8):
            ab = action[a | b] if (a & b) == 0 else (0,) * 32
            require(tuple(apply(action[a], y) for y in action[b]) == ab,
                    "module law")
    return action


def differential(action, n, sign):
    # Tensor of periodic resolutions, cochains (+) or chains (-).
    dest = mons(n+sign)
    for p in mons(n):
        steps = [(action[1 << i], 32*dest.index(move(p, i, sign)))
                 for i in range(3) if sign > 0 or p[i]]
        for j in range(32):
            yield sum(a[j] << off for a, off in steps)


def homology(action, n, sign):
    d = list(differential(action, n, sign))
    piv, reps = {}, []
    for b in differential(action, n-sign, sign):
        require(apply(d, b) == 0, "d squared")
        insert(piv, b)
    for z in kernel(d):
        if insert(piv, z, 1 << len(reps)) is None:
            reps.append(z)
    return reps, piv


def shift(z, n, i, sign):
    # Degree-one polynomial action, or cap product on Tor: remove x_i
    # (no multiplicity factor) in the divided-power chain indexing.
    ans = 0
    for j, p in enumerate(mons(n)):
        if sign > 0 or p[i]:
            off = 32*mons(n+sign).index(move(p, i, sign))
            ans ^= ((z >> (32*j)) & 0xffffffff) << off
    return ans


def cap_signature(action):
    # T^-3 = Tor_2, T^-2 = Tor_1.  Compute the ranks to the direct sum
    # of two copies of Tor_1 for all pairs of distinct nonzero linear forms.
    source, _ = homology(action, 2, -1)
    target, piv = homology(action, 1, -1)
    h = len(target)
    cap = [[coords(piv, shift(z, 2, i, -1)) for z in source] for i in range(3)]
    maps = {x: [apply(c, x) for c in zip(*cap)] for x in range(1, 8)}
    pairs = {(x, y): rank(u ^ (v << h) for u, v in zip(maps[x], maps[y]))
             for x, y in combinations(maps, 2)}
    return len(source), h, pairs


def positive_bases(action):
    # Find the simultaneous lifts of all 15 degree-four monomials by
    # solving the homogeneous linear syzygies x_i h_p = x_j h_q in H^2.
    rep, _ = homology(action, 1, 1)
    h2, piv = homology(action, 2, 1)
    n = len(rep)
    require((n, len(h2)) == (18, 27), "H1, H2")
    mult = [[coords(piv, shift(z, 1, i, 1)) for z in rep] for i in range(3)]
    cols = [0] * (n*len(mons(4)))
    seen, off = {}, 0
    for j, p in enumerate(mons(4)):
        for i in range(3):
            q = move(p, i)
            if q in seen:
                for a, b in [(j, i), seen[q]]:
                    for v, c in enumerate(mult[b]):
                        cols[a*n+v] ^= c << off
                off += len(h2)
            else:
                seen[q] = j, i
    sol = list(kernel(cols))
    require(len(sol) == 1, "unique nonzero lift over F2")
    lift = {p: apply(rep, (sol[0] >> (j*n)) & ((1 << n)-1))
            for j, p in enumerate(mons(4))}
    bases = {}
    for m in (1, 2, 3):
        reps, piv = homology(action, m, 1)
        if m > 1:
            nxt = {}
            for p, z in lift.items():
                for i in range(3):
                    q, y = move(p, i), shift(z, m-1, i, 1)
                    if q in nxt:
                        require(coords(piv, y ^ nxt[q]) == 0, "shift relation")
                    nxt[q] = y
            lift = nxt
        # The first summand consists of monomials times the added k.
        vectors = [1 << (32*j) for j in range(len(mons(m)))]
        vectors.extend(lift[p] for p in mons(m+3))
        d = list(differential(action, m, 1))
        require(all(not apply(d, v) for v in vectors), "global cocycle")
        require(rank(coords(piv, v) for v in vectors) == len(reps) == len(vectors),
                "global basis")
        bases[m] = [[(j, (v >> (32*j)) & 0xffffffff) for j in range(len(mons(m)))
                     if (v >> (32*j)) & 0xffffffff] for v in vectors]
    return bases


# R = F2[t]/(t^s); a bit at 8*e + b represents t^e times A-monomial b.
def product(a, b, s):
    out = 0
    for i in bits(a):
        for j in bits(b):
            if (i & j & 7) == 0 and i+j < 8*s:
                out ^= 1 << (i+j)
    return out


def evaluate(p, b, s):
    res = 1
    for i, n in enumerate(p):
        for _ in range(n):
            res = product(res, b[i], s)
    return res


def act(action, poly, v):
    # v belongs to M; output in M tensor R.
    out = 0
    for c in bits(poly):
        out ^= (apply(action[c & 7], v) if c & 7 else v) << (32*(c//8))
    return out


def test_map(action, bases, s, D):
    # Write w -> D = sum_i T_i b_i by assigning a term to its first factor.
    b, alpha = [0]*3, [0]*3
    for j in bits(D):
        a = j & 7
        require(a != 0, "augmentation")
        i = (a & -a).bit_length()-1
        b[i] ^= 1 << (j - (1 << i))
        if a == 1 << i:
            alpha[i] ^= 1 << (j-a)
    unit = next(i for i in range(3) if alpha[i] & 1)
    mask = (1 << (32*s))-1
    piv = {}
    dcols = []
    for j in range(32):
        y = act(action, D, 1 << j)
        dcols.append(y)
        for e in range(s):
            insert(piv, (y << (32*e)) & mask)

    def local_diff(z):
        y = 0
        for e in range(s):
            y ^= apply(dcols, (z >> (32*e)) & 0xffffffff) << (32*e)
        return y & mask

    require(all(local_diff(y) == 0 for y in dcols), "local square zero")
    require(len(piv) == 15*s, "local positive homology dimension 2s")
    columns = {}
    for m, vectors in bases.items():
        powers = [evaluate(p, b, s) for p in mons(m)]
        cols = []
        for v in vectors:
            z = 0
            for i, val in v:
                z ^= act(action, powers[i], val)
            cols.append(z)
        columns[m] = cols
    # Choose the second local generator from the actual degree-one
    # restriction of the global lift of x_unit^4. Its evaluation is 1
    # since a unit to the fourth power is 1 for the sampled s <= 3.
    p = tuple(4 if i == unit else 0 for i in range(3))
    second = columns[1][3+mons(4).index(p)]
    require(evaluate(p, alpha, s) == 1, "anchor evaluation")
    for j, v in enumerate((1, second)):
        require(local_diff(v) == 0, "local generator is a cycle")
        for e in range(s):
            require(insert(piv, (v << (32*e)) & mask, 1 << (s*j+e)) is None,
                    "local basis independence")
    # Compare actual projected columns to the two polynomial evaluations.
    observed = {}
    for m, cols in columns.items():
        want = []
        for j in range(2):
            for p in mons(m+3*j):
                coeff = evaluate(p, alpha, s)
                want.append(sum(1 << (s*j+i//8) for i in bits(coeff)))
        observed[m] = [coords(piv, z) for z in cols]
        require(observed[m] == want, ("restriction", s, D, m))
    return observed


def probes():
    # All 112 augmented flat F2-points; every dual-number linear lift
    # with and without a prescribed nonlinear perturbation; third-order examples.
    for a in range(1, 8):
        x = sum(1 << (1 << i) for i in bits(a))
        for h in range(16):
            yield 1, x | sum(1 << (3, 5, 6, 7)[j] for j in bits(h))
        for b in range(8):
            y = x | sum(1 << (8+(1 << i)) for i in bits(b))
            yield 2, y
            yield 2, y | (1 << 3) | (1 << 13) | (1 << 15)
        yield 3, x | (1 << 9) | (1 << 14) | (1 << 18) | (1 << 23)


def span_ranks(batch, s, m):
    # Product target: k, diagonal R, independent R coefficients.
    w = 2*s
    mask = (1 << s)-1
    flat = [sum(1 << (w*i+j*s) for i in range(len(batch)) for j in range(2))
            * (mask >> e) for e in range(s)]
    joint = [sum(x << (w*i) for i, x in enumerate(column))
             for column in zip(*(a[m] for a in batch))]
    shared = [(z & flat[e]) << e for z in joint for e in range(s)]
    independent = [(z >> (w*i) & ((1 << w)-1)) << (w*i)
                   for z in shared for i in range(len(batch))]
    return rank(joint), rank(shared), rank(independent)


def run():
    tests = list(probes())
    require(len(tests) == len(set(tests)) == 231, "sample size")
    signatures = []
    # Each row lists (k, diagonal, independent) ranks for m=1,2,3.
    expected = {
        1: [(10, 10, 14), (13, 13, 14), (14, 14, 14)],
        2: [(10, 20, 28), (13, 26, 28), (14, 28, 28)],
        3: [(18, 30, 42), (24, 39, 42), (29, 42, 42)],
    }
    diagrams = joint_count = pair_count = 0
    for xi in range(8):
        action = extension(xi)
        n, h, pairs = cap_signature(action)
        require((n, h) == ((6, 4) if xi else (7, 6)), "Tor dimensions")
        if xi:
            hits = {a for pair, v in pairs.items() if v == 3 for a in pair}
            plane = {x for x in range(1, 8) if (x & xi).bit_count() % 2 == 0}
            require(hits == plane and all(
                v == (3 if x in plane and y in plane else 4)
                for (x, y), v in pairs.items()), "plane from cap products")
            pair_count += len(pairs)
        else:
            require(set(pairs.values()) == {6}, "split cap ranks")
            pair_count += len(pairs)
        signatures.append((n, h, tuple(pairs.values())))
        bases = positive_bases(action)
        batches = {1: [], 2: [], 3: []}
        for s, D in tests:
            result = test_map(action, bases, s, D)
            diagrams += len(result)
            if s == 3 or (s == 2 and D & (1 << 3)) or (s == 1 and D & (1 << 7)):
                batches[s].append(result)
        # Use exactly seven maps at each order.
        for s, batch in batches.items():
            if s < 3:
                batch = batch[::8]
            require(len(batch) == 7, "batch size")
            for m in (1, 2, 3):
                ranks = span_ranks(batch, s, m)
                require(ranks[0] <= ranks[1] <= ranks[2] == 14*s, "span ranks")
                require(ranks == expected[s][m-1], "joint profile")
                joint_count += 1
    require(len(set(signatures)) == 8, "distinct negative signatures")
    print("PASS: 8 F2 pushouts; 231 maps each in degrees 1..3;"
          f" {diagrams} restriction matrices")
    print(f"PASS: {joint_count} joint span triples;"
          " order 3 degree 1 ranks (18, 30, 42)")
    print(f"PASS: {pair_count} joint cap ranks; split case and 7 hyperplanes distinguished")


def negative():
    # False prediction: equality on these seven third-order test diagrams
    # forces equal joint negative multiplication ranks for (x_2, x_3).
    observed, cap = [], []
    for xi in (1, 2):
        action = extension(xi)
        bases = positive_bases(action)
        observed.append([test_map(action, bases, s, D)
                         for s, D in probes() if s == 3])
        cap.append(cap_signature(action)[2][2, 4])
    if (len(observed[0]) == 7 and observed[0] == observed[1]
            and cap == [3, 4]):
        print("EXPECTED REJECTION: matching positive tests do not force equal cap ranks",
              file=sys.stderr)
        return 1
    return 2


if __name__ == '__main__':
    if sys.argv[1:] == ['--negative-fixture']:
        sys.exit(negative())
    if sys.argv[1:]:
        sys.exit(2)
    run()
