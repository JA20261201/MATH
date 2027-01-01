"""Finite F2 verification of cone differentials over small truncated rings.

S = F2[t, e1, e2]/(t**n, e1**2, e2**2), n=2 or 3.
Ring elements are bit vectors. No external dependencies.
"""
import random
import sys


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def basis(n, i, e):
    return 1 << (e*n+i)


def support(v):
    while v:
        b = v & -v
        yield b.bit_length()-1
        v ^= b


def mul(n, x, y):
    z = 0
    for a in support(x):
        ea, ia = divmod(a, n)
        for b in support(y):
            eb, ib = divmod(b, n)
            if not (ea & eb) and ia + ib < n:
                z ^= basis(n, ia+ib, ea|eb)
    return z


def add_column(pivots, col):
    while col:
        j = col.bit_length()-1
        if j not in pivots:
            pivots[j] = col
            return True
        col ^= pivots[j]
    return False


def rank(cols):
    pivots = {}
    for col in cols:
        add_column(pivots, col)
    return len(pivots)


def reduce_col(col, pivots):
    # Reduce all pivot coordinates, including pivots below a nonpivot.
    for j in sorted(pivots, reverse=True):
        if (col >> j) & 1:
            col ^= pivots[j]
    return col


def kernel(cols):
    pivots = {}
    ans = []
    for i, col in enumerate(cols):
        src = 1 << i
        while col:
            j = col.bit_length() - 1
            if j not in pivots:
                pivots[j] = (col, src)
                break
            v, w = pivots[j]
            col ^= v
            src ^= w
        else:
            ans.append(src)
    return ans


def action(cols, v):
    z = 0
    for i in support(v):
        z ^= cols[i]
    return z


def companion_power(l):
    # Monic polynomial (t^2+t+1)^l, then multiplication by t modulo it.
    poly = 1
    for _ in range(l):
        poly = poly ^ (poly << 1) ^ (poly << 2)
    d = 2*l
    return [1 << (i+1) for i in range(d-1)] + [poly ^ (1 << d)]


def jordan(parts):
    allcols = []
    k = 0
    for l in parts:
        b = companion_power(l)
        allcols += [v << k for v in b]
        k += len(b)
    return allcols


def scalar_cols(n, a):
    return [mul(n, a, 1 << i) for i in range(4*n)]


def cone(n, x, y, z, h, jcols):
    d = 4*n
    r = len(jcols)
    width = d*r
    vsize = 3*width
    ringx = scalar_cols(n, x)
    ringy = scalar_cols(n, y)
    ringz = scalar_cols(n, z)
    ringh = scalar_cols(n, h)
    cols = []
    # P is the map between top U and bottom V. Both have dimension 3r
    # over S. The diagonal H acts on both.
    for a in range(3):
        for b in range(r):
            for i in range(d):
                if a == 0:
                    p = ringx[i] << (b*d)
                    for k in support(jcols[b]):
                        p ^= ringy[i] << (2*width+k*d)
                elif a == 1:
                    p = (ringz[i] << (b*d)) ^ (ringy[i] << (width+b*d))
                else:
                    p = (ringx[i] << (width+b*d)) ^ (ringz[i] << (2*width+b*d))
                diag = ringh[i] << (a*width+b*d)
                cols.append(diag ^ (p << vsize))
    for a in range(3):
        for b in range(r):
            for i in range(d):
                cols.append(ringh[i] << (vsize+a*width+b*d))
    require(all(action(cols, c) == 0 for c in cols), "D squared is nonzero")
    # The intersection of the bottom omega plane with im(D) is
    # computed via a quotient of the entire ambient space, not a
    # guessed row-reduced version of P.
    pivots = {}
    for v in cols:
        add_column(pivots, v)
    rho = len(pivots)
    omega_space = [
        basis(n, i, 3) << (vsize+a*width+b*d)
        for a in range(3) for b in range(r) for i in range(n)
    ]
    require(all(action(cols, v) == 0 for v in omega_space), "omega not cycles")
    for v in omega_space:
        add_column(pivots, v)
    image = len(pivots)-rho
    homology = len(cols)-2*rho
    return rho, homology, image, len(omega_space)-image


def expected(n, x, y, z, h, r):
    dim = 4*n
    hc = scalar_cols(n, h)
    ann = kernel(hc)
    hs = {}
    for v in hc:
        add_column(hs, v)
    require(all(action(hc, v) == 0 for v in hc), "H squared is nonzero")
    require(len(ann) == dim-len(hs), "bad Ann(H)")
    exact = len(ann) == len(hs)
    if ((h >> n) & 1) or ((h >> (2*n)) & 1):
        require(exact, "unit linear coefficient did not imply exactness")
    if not ((x | y | z) & 1):
        require(exact, "input lacks a unit chart and H is not exact")
        return 0, 0, 0
    # Rank of the sum XYZ Ann(H)+HS in S.
    f = mul(n, mul(n, x, y), z)
    image = dict(hs)
    for v in ann:
        add_column(image, mul(n, f, v))
    ideal_rank = n-rank(reduce_col(basis(n, i, 3), image) for i in range(n))
    quotient = n-ideal_rank
    # Homology of cone contains two contributions of same size:
    # ker P and coker P on Ann(H)/HS. The 2r identity block part
    # contributes zero and the residual scalar is XYZ.
    local_homology = 2*r*(len(ann)-len(image))
    return local_homology, r*quotient, ideal_rank


def naive(n, x, y, z, h):
    # Incorrect predictor using only reduced chart and linear coefficients.
    mask = (1 << n)-1
    a = mul(n, mul(n, x&mask, y&mask), z&mask)
    b = (h >> n) & mask
    c = (h >> (2*n)) & mask
    return rank(mul(n, f, 1 << i) for f in (a, b, c) for i in range(n))


def replay():
    js = [jordan((1, 3)), jordan((2, 2))]
    for J in js:
        require(rank(J) == len(J) and rank(v ^ (1 << i) for i, v in enumerate(J)) == len(J),
                "monodromy has eigenvalue zero or one")
    # Check the candidate Jordan patterns really differ. Evaluate f(J)^2.
    fsquares = []
    for J in js:
        f = [action(J, v) ^ v ^ (1 << i) for i, v in enumerate(J)]
        fsquares.append(rank(action(f, v) for v in f))
    require(fsquares == [2, 0], "bad Jordan controls")
    rng = random.Random(316)
    checks = exact_count = nonlinear_count = 0
    for n in (2, 3):
        b1, b2, om = 1 << n, 1 << (2*n), 1 << (3*n)
        mask = (1 << n)-1
        cases = [
            (1, 0, 0, 0),
            (1, 0, 0, om),
            (1, 0, 0, om << 1),
            (0, 0, 0, b1),
            (b1, b2, om, b1 ^ om),
            (1, b1, b2, 0),
            (1+b1, 2, b2^2, om<<1),
            (1, 2, 2, (b1^b2)<<1),
            (1, 2, 2, (b1<<1)^om),
            (1, 1, 1, (b1<<1)^(b2<<1)),
        ]
        # Deterministic randomized coverage across all three unit charts
        # and linear-unit H. The random cases include nonlinear H and
        # nilpotent perturbations of X,Y,Z.
        for i in range(45):
            xyz = [rng.getrandbits(4*n) for _ in range(3)]
            h = rng.getrandbits(4*n) & ~mask
            if i % 5 == 0:
                xyz = [v & ~1 for v in xyz]
                h |= b1 if i % 2 == 0 else b2
            else:
                xyz[i%3] |= 1
                if i % 2 == 0:
                    h &= ~(b1 | b2)
            cases.append((*xyz, h))
        for x,y,z,h in cases:
            target, omega, i_rank = expected(n,x,y,z,h,8)
            results = [cone(n,x,y,z,h,J) for J in js]
            require(results[0] == results[1], ("cone comparison", n,x,y,z,h,results))
            actual = results[0]
            require(actual[1:] == (target,omega,24*n-omega),
                    ("cone prediction", n,x,y,z,h,actual,target,omega))
            if ((h >> n) & 1) or ((h >> (2*n)) & 1):
                require(actual[1] == actual[2] == 0, "not exact")
                exact_count += 1
            if ((x|y|z) & 1) and i_rank != naive(n,x,y,z,h):
                nonlinear_count += 1
            checks += 1
    require(nonlinear_count > 0, "nonlinear controls did not differ")
    print(f"PASS: {checks} paired full F2 cone comparisons over truncated rings")
    print(f"PASS: {exact_count} unit-linear exact cases; {nonlinear_count} nonlinear ideal differences")


def negative():
    # H=omega: all bottom omega directions are boundaries, though the
    # linear coefficients of H vanish and XYZ=0. Hence the naive formula
    # predicts r*n for the image whereas the actual image is zero.
    n, r = 2, 8
    x, y, z, h = 1, 0, 0, basis(n, 0, 3)
    _, hom, image, _ = cone(n,x,y,z,h,jordan((1,3)))
    expect_hom, expect_image, _ = expected(n,x,y,z,h,r)
    if (hom,image) != (expect_hom,expect_image):
        return 2
    if image != r*(n-naive(n,x,y,z,h)):
        print("EXPECTED REJECTION: ignoring nonlinear terms miscounts the omega image", file=sys.stderr)
        return 1
    return 2


if __name__ == '__main__':
    if sys.argv[1:] == ['--negative-fixture']:
        sys.exit(negative())
    if sys.argv[1:]:
        sys.exit(2)
    replay()
