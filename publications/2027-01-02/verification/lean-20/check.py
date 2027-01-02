#!/usr/bin/env python3
"""Finite controls for C326, eq:pair, eq:quot and eq:loss (not a proof).

Enumerate functions via paths in the Cayley graph, check every crossed
equation, then take actual cosets. No matrix ranks, norm constraints or
pair criterion are used to obtain either cohomology group.
"""

from itertools import product
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


class Space:
    """An integer labels a vector by its base-p digits, low digit first."""

    def __init__(self, p, n):
        self.p = p
        self.M = tuple(range(p**n))
        self.basis = tuple(p**i for i in range(n))
        digits = [tuple(a // e % p for e in self.basis) for a in self.M]
        self.plus = tuple(tuple(sum(e * ((i + j) % p)
                                    for e, i, j in zip(self.basis, x, y))
                                for y in digits) for x in digits)
        self.neg = tuple(row.index(0) for row in self.plus)
        self.steps = [next((a - e, j) for j, e in enumerate(self.basis)
                           if a // e % p) for a in self.M[1:]]

    def linear(self, *columns):
        require(len(columns) == len(self.basis), "column count")
        table = [0]
        for prev, j in self.steps:
            table.append(self.plus[table[prev]][columns[j]])
        return tuple(table)

    def add(self, a, b):
        return self.plus[a][b]

    def pointwise(self, a, b):
        require(len(a) == len(b), "cochain lengths")
        return tuple(self.plus[i][j] for i, j in zip(a, b))

    def power(self, a, exponent):
        out = self.M
        for _ in range(exponent):
            out = compose(a, out)
        return out

    def dim(self, space):
        size = len(space)
        d = 0
        while size > 1 and size % self.p == 0:
            size //= self.p
            d += 1
        require(size == 1, "size is not a field power")
        return d


def compose(a, b):
    return tuple(a[t] for t in b)


def quotient(space, subspace, add):
    """Return the least representative of each element's coset."""
    require(bool(subspace) and subspace <= space, "invalid subspace")
    rep = {}
    for z in space:
        if z not in rep:
            coset = {add(z, b) for b in subspace}
            require(z in coset and coset <= space and coset.isdisjoint(rep)
                    and len(coset) == len(subspace), "coset partition")
            rep.update(dict.fromkeys(coset, min(coset)))
    return rep


def bar(V, x, y, r, s):
    """Index x^i y^j by i+r*j. For s=1 use just the first factor."""
    size = r * s
    mul = [[(g + h) % r + r * ((g // r + h // r) % s)
            for h in range(size)] for g in range(size)]
    actions = [V.M]
    path = []
    for g in range(1, size):
        # Every cocycle must have these values along a spanning tree.
        step = 0 if g % r else 1
        parent = g - (1 if step == 0 else r)
        actions.append(compose(actions[parent], (x, y)[step]))
        path.append((parent, step))
    require(all(compose(actions[g], actions[h]) == actions[mul[g][h]]
                for g in range(size) for h in range(size)), "action table")

    cycles = set()
    plus = V.plus
    for values in product(V.M, repeat=1 if s == 1 else 2):
        z = [0]
        for parent, step in path:
            z.append(plus[z[parent]][actions[parent][values[step]]])
        if all(z[gh] == plus[z[g]][actions[g][z[h]]]
               for g, row in enumerate(mul) for h, gh in enumerate(row)):
            cycles.add(tuple(z))
    boundaries = {tuple(plus[a[m]][V.neg[m]] for a in actions) for m in V.M}
    require(boundaries <= cycles, "principal cochain not crossed")
    return quotient(cycles, boundaries, V.pointwise)


def assign(mapping, key, value):
    require(mapping.setdefault(key, value) == value, "representative dependence")


def verify(V, N, T, r, s, witness=None, wrong=False):
    M = V.M
    x, y = V.pointwise(M, N), V.pointwise(M, T)
    global_h = bar(V, x, y, r, s)
    local_h = bar(V, x, y, r, 1)
    restriction = {}
    for z, cls in global_h.items():
        assign(restriction, cls, local_h[z[:r]])
    image = set(restriction.values())
    fixed = {z for z in set(local_h.values()) if local_h[compose(y, z)] == z}
    require(image <= fixed, "restriction outside invariant classes")

    def local_add(a, b):
        return local_h[V.pointwise(a, b)]

    coker = quotient(fixed, image, local_add)
    D = V.dim(set(coker.values()))

    # Only now construct the manuscript's prediction.
    nr, ts = V.power(N, r - 1), V.power(T, s - 1)
    K = {a for a in M if not nr[a]}
    L = {b for b in M if not ts[b]}
    NM, NL, TK = set(N), {N[b] for b in L}, {T[a] for a in K}
    pairs = {(a, b) for a in K for b in L if T[a] == N[b]}
    require({(z[1], z[r]) for z in global_h} == pairs
            and len(global_h) == len(pairs), "eq:pair")
    require({z[1] for z in local_h} == K and len(local_h) == len(K),
            "local evaluation")
    local_model = quotient(K, NM, V.add)
    require(all(cls[1] == local_model[z[1]] for z, cls in local_h.items()),
            "local H^1 is not K/NM")
    numerator = TK & NM
    denominator = NL if wrong else TK & NL
    require(denominator <= numerator, "raw denominator NL not contained in TK "
            "(T=0, N nonzero square-zero, r=s=2)")
    target = quotient(numerator, denominator, V.add)
    ambient = quotient(NM, NL, V.add)
    induced, obstruction = {}, {}
    for z, cls in local_h.items():
        u = z[1]
        require((cls in fixed) == (T[u] in NM), "fixed-class test")
        if cls in fixed:
            assign(obstruction, cls, ambient[T[u]])
            assign(induced, coker[cls], target[T[u]])
    require({cls for cls, value in obstruction.items() if value == 0} == image,
            "obstruction kernel differs from restriction image")
    require(set(induced) == set(coker.values())
            and set(induced.values()) == set(target.values())
            and len(set(induced.values())) == len(induced), "eq:quot bijection")
    # Checking all sums proves F_p-linearity for these prime-field fixtures.
    for a, b in product(induced, repeat=2):
        require(induced[coker[local_add(a, b)]] == target[V.add(induced[a], induced[b])],
                "eq:quot additivity")
    expanded = {V.add(a, b) for a in NL for b in numerator}
    require(set(obstruction.values()) == {ambient[a] for a in expanded},
            "obstruction image")
    f = V.dim(set(ts))
    loss = V.dim({ts[a] for a in M if not N[a]})
    require(V.dim(NM) - V.dim(NL) == f - loss
            and D == f - loss - (V.dim(NM) - V.dim(expanded)), "eq:loss")
    if witness is not None:
        u, a = witness
        cls = next(cls for z, cls in local_h.items() if z[1] == u)
        require(cls in fixed and cls not in image and T[u] == a
                and induced[coker[cls]] == target[a] != 0, "nonliftable witness")
    return D


def sweep(V, r, s, fixed_T=None):
    """Enumerate every matrix, not just triangular ones or orbit types."""
    mats = [V.linear(*cols) for cols in product(V.M, repeat=len(V.basis))]
    left = [A for A in mats if not any(V.power(A, r))]
    right = ([A for A in mats if not any(V.power(A, s))]
             if fixed_T is None else [fixed_T])
    count = positive = 0
    for N, T in product(left, right):
        if compose(N, T) == compose(T, N):
            positive += int(verify(V, N, T, r, s) > 0)
            count += 1
    return count, positive


def main():
    V = Space(2, 2)
    if sys.argv[1:] == ["--negative-control"]:
        verify(V, V.linear(0, 1), V.linear(0, 0), 2, 2, wrong=True)
        return 2
    require(not sys.argv[1:], "usage: python3 -I -B check.py [--negative-control]")
    # Pin coverage so silently skipping a family cannot yield a passing run.
    for n, r, s, total, positive in [
            (1, 2, 2, 1, 0), (2, 2, 2, 10, 0), (3, 2, 2, 148, 0),
            (3, 4, 2, 232, 21), (3, 2, 4, 232, 0)]:
        count, pos = sweep(Space(2, n), r, s)
        require((count, pos) == (total, positive), "binary sweep counts")
        print(f"F2 n={n} orders=({r},{s}): {count} commuting pairs, {pos} positive")

    V = Space(2, 4)
    u, v, a, b = V.basis
    T = V.linear(a, b, 0, 0)
    require(verify(V, V.linear(0, a, 0, 0), T, 2, 2, (u, a)) == 1, "Klein four")
    print("F2 n=4 orders=(2,2): D=1; [u] invariant, not liftable; [u] -> [a]")
    count, pos = sweep(V, 2, 2, T)
    require((count, pos) == (28, 3), "fixed-T sweep counts")
    print(f"F2 n=4 fixed T: {count} commuting square-zero N, {pos} positive")
    require(verify(V, T, T, 4, 2, (u, a)) == 2, "two-dimensional cokernel")
    require(verify(V, V.linear(0, 0, 0, u), V.linear(0, u, v, a), 2, 4,
                   (v, u)) == 1, "order-four y")
    # Nonzero denominator AND nonzero cokernel; T(NM) is nonzero here.
    V = Space(2, 6)
    N = V.linear(2, 0, 16, 32, 0, 0)
    T = V.linear(2, 0, 8, 0, 32, 0)
    require(verify(V, N, T, 4, 2, (1, 2)) == 1, "mixed block")
    V = Space(3, 3)
    for r in (3, 9):
        require(verify(V, V.linear(0, 0, 1), V.linear(0, 1, 3), r, 3,
                       (3, 1)) == 1, "odd characteristic")
    print("F2 orders=(4,2),(2,4); mixed block; F3 orders=(3,3),(9,3): passed")
    print("PASS: finite crossed equations, restriction, explicit eq:quot map, eq:loss")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as error:
        sys.exit(f"FAIL: {error}")
