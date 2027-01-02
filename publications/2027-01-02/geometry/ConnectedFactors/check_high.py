"""Exact checks of the odd-characteristic mixed-characteristic family.

All arithmetic uses finite canonical residue representatives.
Run using python3 -I -B check_high.py [--negative-control].
"""

from itertools import product
import sys


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


class Ring:
    """Z[X]/(X^d, p^2-c*p*X^(d-1)): polynomial coefficient tuples."""

    def __init__(self, p, d, c):
        self.p, self.d, self.c, self.mod = p, d, c, p * p
        self.zero = (0,) * d
        self.pg = (p,) + (0,) * (d - 1)
        self.soc = (0,) * (d - 1) + (p,)
        self.xs = tuple(tuple(int(i == j) for i in range(d))
                        for j in range(1, d))
        self.gens = (self.pg,) + self.xs

    def normal(self, x):
        result = [v % self.mod for v in x]
        result[-1] = (result[-1] + x[0] // self.mod * self.c * self.p) % self.mod
        return tuple(result)

    def add(self, x, y):
        return self.normal(tuple(a + b for a, b in zip(x, y)))

    def mul(self, x, y):
        result = [0] * self.d
        for i in range(self.d):
            for j in range(self.d - i):
                result[i + j] += x[i] * y[j]
        return self.normal(result)

    def maximal(self):
        return product(range(0, self.mod, self.p), *([range(self.mod)] * (self.d - 1)))

    def check_squares_and_tangent(self):
        p, d = self.p, self.d
        pp = self.mul(self.pg, self.pg)
        check(pp == (0,) * (d - 1) + ((self.c * p) % self.mod,),
              "wrong p squared")
        check(self.mul(self.pg, self.xs[-1]) == self.soc
              and all(self.mul(self.soc, g) == self.zero for g in self.gens),
              "wrong top socle product")
        socle = {x for x in self.maximal()
                 if self.mul(x, self.pg) == self.zero
                 and self.mul(x, self.xs[0]) == self.zero}
        expected_socle = {(0,) * (d - 1) + (i * p,) for i in range(p)}
        check(socle == expected_socle, "wrong local socle")
        independent = 0
        for (a, b), (c, f) in product(product(range(p), repeat=2), repeat=2):
            if (a * f - b * c) % p:
                x = (a * p, b) + (0,) * (d - 2)
                y = (c * p, f) + (0,) * (d - 2)
                xy = self.mul(x, y)
                # Coordinates on m^2/m^3: pX and X^2. These are
                # independent (d >= 3); p^2 lies in the top socle.
                check((xy[1] // p, xy[2] % p) != (0, 0),
                      "orthogonal independent tangent vectors")
                independent += 1
        return independent


class Sum:
    """A_0 # A_0, identifying the two elements p*X^(d-1)."""

    def __init__(self, ring):
        self.r = ring
        self.zero = (ring.zero, ring.zero)
        self.soc = (ring.soc, ring.zero)

    def normal(self, a, b):
        last = b[-1]
        p = self.r.p
        a = a[:-1] + ((a[-1] + last - last % p) % self.r.mod,)
        return a, b[:-1] + (last % p,)

    def add(self, x, y):
        return self.normal(self.r.add(x[0], y[0]), self.r.add(x[1], y[1]))

    def mul(self, x, y):
        return self.normal(self.r.mul(x[0], y[0]), self.r.mul(x[1], y[1]))

    def repeat(self, x, n):
        result = self.zero
        while n:
            if n & 1:
                result = self.add(result, x)
            x = self.add(x, x)
            n >>= 1
        return result


def image_table(core, ambient, gens):
    """Map canonical maximal-ideal representatives via additive generators.

    Test addition and multiplication by every additive generator for every
    representative. By biadditivity and additive generation this checks the
    entire maximal-ideal map, without a quadratic-size multiplication table.
    """
    scales = [[ambient.repeat(g, j) for j in range(core.mod)] for g in gens]
    images = {}
    for x in core.maximal():
        value = scales[0][x[0] // core.p]
        for i in range(1, core.d):
            value = ambient.add(value, scales[i][x[i]])
        images[x] = value
    check(len(set(images.values())) == len(images), "noninjective factor map")
    check(images[core.zero] == ambient.zero and images[core.soc] == ambient.soc,
          "wrong zero or identified socle")
    for x, value in images.items():
        for g, image_g in zip(core.gens, gens):
            check(images[core.add(x, g)] == ambient.add(value, image_g),
                  "factor addition mismatch")
            check(images[core.mul(x, g)] == ambient.mul(value, image_g),
                  "factor multiplication mismatch")
    return set(images.values()), len(images) * len(gens)


def check_case(p, d, broken=False):
    base = Ring(p, d, 0)
    plus = Ring(p, d, 2)
    minus = Ring(p, d, -2)
    r = Sum(base)
    zero = base.zero
    e1, e2 = (base.pg, zero), (zero, base.pg)
    x1 = tuple((v, zero) for v in base.xs)
    x2 = tuple((zero, v) for v in base.xs)
    t = x1[-1] if broken else r.add(x1[-1], x2[-1])
    scalar_p = r.add(e1, e2)
    h1 = r.add(e1, t)
    h2 = r.add(e2, r.repeat(t, p * p - 1))
    check(r.add(h1, h2) == scalar_p, "wrong common scalar p")
    check(r.mul(h1, h2) == r.zero, "nonzero mixed product h1*h2")
    check(all(r.mul(h1, x) == r.zero for x in x2)
          and all(r.mul(h2, x) == r.zero for x in x1), "nonzero crossed generators")
    check(r.mul(h1, h1) == r.mul(scalar_p, h1) == r.repeat(r.soc, 2),
          "wrong h1 square")
    check(r.mul(h2, h2) == r.mul(scalar_p, h2) == r.repeat(r.soc, p - 2),
          "wrong h2 square")
    check(r.mul(h1, x1[-1]) == r.mul(h2, x2[-1]) == r.soc,
          "wrong socle images")
    check(r.mul(scalar_p, scalar_p) == r.zero, "wrong ambient characteristic")
    gens1, gens2 = (h1,) + x1, (h2,) + x2
    J1, count1 = image_table(plus, r, gens1)
    J2, count2 = image_table(minus, r, gens2)
    check(J1 & J2 == {r.repeat(r.soc, a) for a in range(p)},
          "wrong intersection")
    check(all(r.mul(x, y) == r.zero for x, y in product(gens1, gens2)),
          "nonorthogonal factor generators")
    # A_0#A_0 maximal ideal has size p^(4*d-3) by normal forms.
    # The two image groups lie there. Their intersection computation
    # certifies that the sum of the images exhausts this maximal ideal.
    check(all(x[0][0] % p == x[1][0] % p == 0 for x in J1 | J2),
          "image outside maximal ideal")
    check(len(J1) * len(J2) == p * p ** (4 * d - 3),
          "factor sum fails to cover maximal ideal")
    tangent = sum(k.check_squares_and_tangent() for k in (base, plus, minus))
    print(f"PASS p={p}, d={d}: factor maps verified on {count1 + count2} element-generator pairs")
    print(f"PASS p={p}, d={d}: common socle, distinct factor characteristics; {tangent} tangent pairs")


def main(args):
    if args not in ([], ["--negative-control"]):
        raise SystemExit("usage: check_high.py [--negative-control]")
    check_case(3, 3, bool(args))
    check_case(3, 4)
    check_case(5, 3)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except ValueError as error:
        sys.exit(f"FAIL: {error}")
