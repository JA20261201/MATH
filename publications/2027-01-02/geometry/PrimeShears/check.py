#!/usr/bin/env python3
"""Finite graph, projection and factor checks, not a proof of general bounds."""
import sys
from itertools import combinations, product


def need(ok, message):
    if not ok:
        raise ValueError(message)


class Radical:
    """Integral additive coordinates. The last digit is the shared socle z.

    Each active block has e=p, x,...,x^(d-1); p*e=c*z, p*x^(d-1)=z.
    Each optional inactive block has w,...,w^13, with w^14=z,
    2=w^4+c*w^13. Carries go strictly to the right.
    """
    def __init__(self, p, active, inactive=()):
        self.p = p
        self.size, self.carry, self.mult = [], {}, {}
        blocks, sources = [], []
        n = 0
        for d, c in active:
            self.size.extend([p] + [p*p]*(d-2) + [p])
            self.carry[n] = [(-1, c)]
            self.carry[n+d-1] = [(-1, 1)]
            self.mult[n, n] = (-1, c)
            for i in range(1, d):
                self.mult[n, n+i] = (n+i, p)
                for j in range(i, d-i):
                    self.mult[n+i, n+j] = (n+i+j, 1)
            blocks.append(((n, n+1), (n+d-1, n+d-2)))
            sources.append([(n, 1)])
            n += d
        for c in inactive:
            need(p == 2, "inactive fixture uses p=2")
            self.size.extend([2]*13)
            for i in range(1, 14):
                terms = []
                for shift, coeff in ((4, 1), (13, c)):
                    if i + shift <= 14:
                        terms.append((-1 if i+shift == 14 else n+i+shift-1, coeff))
                self.carry[n+i-1] = terms
                for j in range(i, 15-i):
                    self.mult[n+i-1, n+j-1] = (-1 if i+j == 14 else n+i+j-1, 1)
            blocks.append(((n,), (n+12,)))
            sources.append([(n+3, 1), (n+12, c)])
            n += 13
        self.size.append(p)
        self.zero = (0,)*len(self.size)
        self.z = self.vec([(-1, 1)])
        self.one_p = self.vec([item for row in sources for item in row])
        self.src = [self.vec(row) for row in sources]
        self.gen = [tuple(self.vec([(i, 1)]) for i in g) for g, _ in blocks]
        self.dual = []
        for (g, dual), xs in zip(blocks, self.gen):
            ys = [self.vec([(dual[0], 1)])]
            if len(g) == 2:
                # x^(d-1) and p*x^(d-2) are dual to e and x.
                ys.append(self.vec([(dual[1], p)]))
            self.dual.append(ys)
            for i, x in enumerate(xs):
                for j, y in enumerate(ys):
                    need(self.mul(x, y) == (self.z if i == j else self.zero), "duality")
        for i in range(n+1):
            x = self.vec([(i, 1)])
            need(self.mul(self.one_p, x) == self.sum((p, x)), "integer action")

    def normal(self, v):
        for i, m in enumerate(self.size):
            if not 0 <= v[i] < m:
                q, v[i] = divmod(v[i], m)
                for j, a in self.carry.get(i, ()):
                    v[j] += q*a
        return tuple(v)

    def vec(self, terms):
        out = list(self.zero)
        for i, a in terms:
            out[i] += a
        return self.normal(out)

    def sum(self, *terms):
        out = list(self.zero)
        for a, v in terms:
            if a:
                for i, x in enumerate(v):
                    out[i] += a*x
        return self.normal(out)

    def mul(self, x, y):
        out = list(self.zero)
        for i, a in enumerate(x):
            if not a:
                continue
            for j, b in enumerate(y):
                if b:
                    key = (i, j) if i <= j else (j, i)
                    if key in self.mult:
                        k, coeff = self.mult[key]
                        out[k] += coeff*a*b
        return self.normal(out)

    def power(self, x, k):
        need(k >= 1, "positive exponents only")
        out = x
        for _ in range(k-1):
            out = self.mul(out, x)
        return out


def compatible(R, i, j):
    """Enumerate both graph blocks independently before testing products."""
    p = R.p
    m, n = len(R.gen[i]), len(R.gen[j])
    def changes(a, b):
        for coeff in product(range(p), repeat=len(R.gen[a])*len(R.gen[b])):
            rows = [coeff[t::len(R.gen[a])] for t in range(len(R.gen[a]))]
            lifts = [R.sum(*zip(row, R.dual[b])) for row in rows]
            yield rows, lifts, [R.sum((1, x), (1, u)) for x, u in zip(R.gen[a], lifts)]
    ok = []
    for (A, U, X), (B, V, Y) in product(changes(i, j), changes(j, i)):
        orthogonal = all(R.mul(x, y) == R.zero for x in X for y in Y)
        skew = all((A[a][b]+B[b][a]) % p == 0 for a in range(m) for b in range(n))
        need(orthogonal == skew, "orthogonality vs transpose")
        if orthogonal:
            ok.append(((i, j, U, A), (j, i, V, B)))
    need(len(ok) == p**(m*n), "pair count")
    return ok


def fixture(p, active, inactive=(), bad=False):
    R = Radical(p, active, inactive)
    a = len(active)
    indices = range(len(R.gen))
    pairs = [compatible(R, i, j) for i, j in combinations(indices, 2)]
    # Column images of skew diagonal blocks evaluated at the active tangent e.
    columns = {(u, v) for u, v, w, t in product(range(p), repeat=4)
               if (2*u) % p == (2*t) % p == (v+w) % p == 0}
    records = {}
    count = 0
    for choices in product(*pairs):
        count += 1
        lifts = [[[(1, x)] for x in xs] for xs in R.gen]
        corr = [[] for i in indices]
        delta = [[0]*len(xs) for xs in R.gen]
        for pair in choices:
            for i, j, U, A in pair:
                for row, x in zip(lifts[i], U):
                    row.append((1, x))
                if i < a:
                    corr[j].append((-1, U[0]))
                    delta[j] = [(x-y) % p for x, y in zip(delta[j], A[0])]
        need(sum(t[0] for t in delta[:a]) % p == 0, "flux balance")
        gens = [[R.sum(*row) for row in rows] for rows in lifts]
        marks = []
        for i in indices:
            source = gens[i][0] if i < a else R.src[i]
            h = source if bad else R.sum((1, source), *corr[i])
            marks.append(h)
            if i < a:
                gens[i][0] = h
        need(R.sum(*[(1, h) for h in marks]) == R.one_p, "projections do not sum to p")
        for i, j in combinations(indices, 2):
            need(all(R.mul(x, y) == R.zero for x in gens[i] for y in gens[j]),
                 "cross product after projection")
        types = []
        for i, h in enumerate(marks):
            if i < a:
                d, c = active[i]
                x = gens[i][1]
                need(R.power(x, d) == R.zero and R.mul(h, R.power(x, d-1)) == R.z,
                     "active truncation and marking")
                sq = R.mul(h, h)
                need(sq == R.mul(R.one_p, h) and sq == R.sum(((c+2*delta[i][0]) % p, R.z)),
                     "active coefficient")
                types.append(sq[-1])
            else:
                w = gens[i][0]
                need(R.power(w, 14) == R.z and R.power(w, 15) == R.zero, "inactive power")
                fits = [c for c in range(2)
                        if R.sum((1, R.power(w, 4)), (c, R.power(w, 13))) == h]
                need(fits == [(inactive[i-a]+delta[i][0]) % p], "inactive coefficient")
                types.append(fits[0])
        # Reduce by actual attainable diagonal columns, not just the predicted count.
        orbit = tuple(min(((u-b) % p, (v-c) % p) for b, c in columns)
                      for u, v in delta[:a]) + tuple(t[0] for t in delta[a:])
        need(records.setdefault(orbit, tuple(types)) == tuple(types), "orbit consistency")
    expected = p**(len(inactive) + (a-1 if p != 2 else 0)) if a else 1
    need(len(set(records.values())) == len(records) == expected, "fixture labels")
    print(f"p={p} active(d,c)={active} inactive={list(inactive)}: graphs={count}, "
          f"shear orbits={len(records)}, coefficients={sorted(records.values())}")


def distinguish_active(p, d):
    # A change of generator must have nonzero x tangent. Try every such element.
    need((d-1) % (p-1) == 0, "degree normalization")
    count = 0
    for c in range(p):
        R = Radical(p, [(d, c)])
        for x in product(*(range(m) for m in R.size)):
            if x[1] % p == 0:
                continue
            count += 1
            top = R.one_p
            for _ in range(d-1):
                top = R.mul(top, x)
            need(top == R.z, "p times changed top power")
        need(R.mul(R.one_p, R.one_p) == R.sum((c, R.z)), "intrinsic coefficient")
    print(f"p={p} d={d}: {count} primitive substitutions over all active labels")


def distinguish_inactive():
    count = 0
    for c in range(2):
        R = Radical(2, [], [c])
        shifts = set()
        for tail in product(range(2), repeat=13):
            x = (1,) + tail
            count += 1
            gap = R.sum((1, R.one_p), (-1, R.power(x, 4)))
            top = R.power(x, 13)
            need(any(R.sum((1, gap), (c-1, top))[:-1]), "deleted labels identified")
            good = R.sum((1, gap), (-c, top))
            if not any(good[:-1]):
                shifts.add(good[-1])
        need(shifts == {0, 1}, "socle shifts not absorbed")
    print(f"p=2 inactive: {count} primitive substitutions, both socle shifts")


def main():
    if sys.argv[1:] == ["--negative-control"]:
        fixture(3, [(3, 0), (5, 0)], bad=True)
        return 2
    need(not sys.argv[1:], "usage: check.py [--negative-control]")
    for p, degrees in [(3, (3, 5)), (2, (3, 4, 5))]:
        for d in degrees:
            distinguish_active(p, d)
    distinguish_inactive()
    fixture(3, [(3, 0), (5, 0)])
    fixture(3, [(3, 1), (5, 1)])
    fixture(2, [(3, 0), (4, 1)])
    fixture(2, [(3, 0), (4, 1), (5, 0)])
    fixture(2, [(3, 0)], [0])
    fixture(2, [], [0, 1])
    print("PASS: ring products, projections, shear orbits and factor labels")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as error:
        sys.exit("FAIL: " + str(error))
