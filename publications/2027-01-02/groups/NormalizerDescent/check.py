#!/usr/bin/env python3
"""Finite controls for the TI family criterion. Python 3.10+, stdlib only.

Run: python3 -I -B check.py  (also with -O)
Negative test: append --negative-control; expect exit 1 for a missed quotient.

Only finite groups, residue maps, permutation slots, equivariant assignments
and fixed vertices are computed. No cohomology, homotopy fixed points or general
theorem are proved.
"""
import argparse
from itertools import combinations, permutations, product
from math import gcd, lcm, prod
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, n))


def key(H):
    return len(H), sorted(H)


class Group:
    """Concrete permutations; after sorting, the identity has index zero."""

    def __init__(self, name, elements, expected_subgroups):
        self.name = name
        el = sorted(set(elements))
        require(el[0] == tuple(range(len(el[0]))), name + ": identity")
        ids = {x: i for i, x in enumerate(el)}
        self.G = frozenset(range(len(el)))
        self.mul = [[ids[tuple(x[k] for k in y)] for y in el] for x in el]
        self.inv = [row.index(0) for row in self.mul]
        self.one = frozenset({0})
        seen = {self.one}
        todo = [self.one]
        # Adjoin each possible next generator. Positive products suffice
        # because the ambient group is finite.
        while todo:
            H = todo.pop()
            for x in self.G - H:
                gens = H | {x}
                K, queue = {0}, [0]
                while queue:
                    y = queue.pop()
                    for g in gens:
                        z = self.mul[y][g]
                        if z not in K:
                            K.add(z)
                            queue.append(z)
                K = frozenset(K)
                if K not in seen:
                    seen.add(K)
                    todo.append(K)
        require(len(seen) == expected_subgroups, name + ": subgroup count")
        self.sub = sorted(seen - {self.one}, key=key)
        self.lines = [L for L in self.sub if prime(len(L))]
        self.conj, self.norm, self.ti = {}, {}, {}
        for H in self.sub:
            copies = [self.conjugate(x, H) for x in range(len(el))]
            self.conj[H] = set(copies)
            self.norm[H] = frozenset(i for i, K in enumerate(copies) if K == H)
            self.ti[H] = all(A & B == self.one
                             for A, B in combinations(self.conj[H], 2))
            require(len(self.norm[H]) * len(self.conj[H]) == len(el),
                    name + ": conjugacy orbit")

    def left(self, x, S):
        return frozenset(self.mul[x][s] for s in S)

    def conjugate(self, x, H):
        return frozenset(self.mul[y][self.inv[x]] for y in self.left(x, H))

    def cosets(self, H):
        return {self.left(x, H) for x in self.G}


def incidence(g, H, L, negative):
    """Form H-orbits on G/L, then take the N/H-orbits on active slots."""
    tag = f"{g.name} |H|={len(H)} |L|={len(L)}: "
    N = g.norm[H]
    X = g.cosets(L)
    active = {}
    while X:
        c = next(iter(X))
        orbit = frozenset(g.left(h, c) for h in H)
        require(orbit <= X, tag + "invalid H-orbit")
        X -= orbit
        stabilizer = {h for h in H if g.left(h, c) == c}
        require(len(stabilizer) * len(orbit) == len(H), tag + "stabilizer")
        if len(stabilizer) == 1:
            continue
        require(len(stabilizer) == len(L), tag + "non-prime stabilizer")
        # Check independence of every representative of every coset in HxL.
        labels = {g.conjugate(g.inv[x], H) for d in orbit for x in d}
        require(len(labels) == 1, tag + "ambiguous conjugate")
        active[orbit] = labels.pop()

    remaining = set(active)
    labels = set()
    while remaining:
        slot = next(iter(remaining))
        moves = {n: frozenset(g.left(n, d) for d in slot) for n in N}
        require({n for n, v in moves.items() if v == slot} == H,
                tag + "N/H action not free")
        block = set(moves.values())
        require(block <= remaining and len(block) * len(H) == len(N),
                tag + "invalid normalizer orbit")
        require({active[v] for v in block} == {active[slot]}
                and active[slot] not in labels, tag + "orbit label collision")
        labels.add(active[slot])
        remaining -= block

    expected = {K for K in g.conj[H] if L <= K}
    require(labels == expected, tag + "incidence labels")
    # Deliberately omit the quotient once: S3/C3 has two raw slots, one orbit.
    omit = negative and g.name == "S3" and len(H) == len(L) == 3
    count = len(active) if omit else len(labels)
    require(count == len(expected),
            tag + f"normalizer descent: slots={count}, conjugates={len(expected)}")
    return count


def sylow_assignments(g, p):
    """Count assignments to each single label G/N(H), for full-p H only.

    The domain is the set of Sylow p-subgroups with its conjugation action.
    We enumerate *all* possible images of a representative P, construct the
    corresponding map, check equivariance, then test constancy on the
    connected components of the graph whose edges are nontrivial overlaps.
    Distinct labels give disjoint targets, so counts add in any labelled list.
    """
    m = len(g.G)
    pp = p
    while m % (pp * p) == 0:
        pp *= p
    sylows = [P for P in g.sub if len(P) == pp]
    P = sylows[0]
    require(g.conj[P] == set(sylows), g.name + ": Sylow transitivity")
    transporters = {Q: [x for x in g.G if g.conjugate(x, P) == Q]
                    for Q in sylows}
    adjacency = {Q: {R for R in sylows if len(Q & R) > 1}
                 for Q in sylows}
    components = []
    remaining = set(sylows)
    while remaining:
        todo = [next(iter(remaining))]
        component = set(todo)
        while todo:
            Q = todo.pop()
            new = adjacency[Q] - component
            component |= new
            todo.extend(new)
        remaining -= component
        components.append(component)
    counts, good = {}, {}
    for H in g.sub:
        full = len(H) % pp == 0
        # Independent group condition: pairwise intersections contain no p.
        good[H] = full and all(len(K & J) % p != 0
                               for K, J in combinations(g.conj[H], 2))
        counts[H] = 0
        if not full:
            continue
        N = g.norm[H]
        for v in g.cosets(N):
            if any(g.left(n, v) != v for n in g.norm[P]):
                continue
            # All transporters must yield the same value for each Q.
            images = {Q: {g.left(x, v) for x in transporters[Q]}
                      for Q in sylows}
            require(all(len(S) == 1 for S in images.values()),
                    g.name + ": ambiguous Sylow assignment")
            f = {Q: S.pop() for Q, S in images.items()}
            require(all(f[g.conjugate(x, Q)] == g.left(x, f[Q])
                        for x in g.G for Q in sylows),
                    g.name + ": Sylow assignment equivariance")
            require(all(Q <= g.conjugate(x, H)
                        for Q in sylows for x in f[Q]),
                    g.name + ": Sylow assignment not contained in target")
            # Check component and edge conditions separately.
            through_components = all(len({f[Q] for Q in C}) == 1
                                     for C in components)
            through_edges = all(f[Q] == f[R]
                                for Q in sylows for R in adjacency[Q])
            require(through_components == through_edges, g.name + ": overlap graph")
            counts[H] += through_components
        require(counts[H] == int(good[H]),
                g.name + f": p={p} individual Sylow assignment count")
    return counts, good


def families(g, negative, max_labels):
    slots = {(H, L): incidence(g, H, L, negative)
             for H in g.sub for L in g.lines}
    for H in g.sub:
        require(g.ti[H] == all(slots[H, L] <= 1 for L in g.lines),
                g.name + ": prime-order test for TI")
    m = len(g.G)
    sylow_data = {p: sylow_assignments(g, p) for p in range(2, m+1)
                  if m % p == 0 and prime(p)}
    total = crt_pass = passed = 0
    prime_tests = existence_pass = existence_fail = all_primes_pass = 0
    redundant_pass = 0
    isolated = set()
    proper_positive = False
    for k in range(1, max_labels + 1):
        # Ordered labels; repeated and conjugate subgroups are not collapsed.
        for family in product(g.sub, repeat=k):
            sizes = tuple(map(len, family))
            coprime = all(gcd(a, b) == 1 for a, b in combinations(sizes, 2))
            volume = prod(sizes) == m
            ti = all(g.ti[H] for H in family)
            image = {tuple(x % n for n in sizes) for x in range(m)}
            injective = len(image) == m
            onto = len(image) == prod(sizes)
            crt = injective and onto
            require(injective == (lcm(*sizes) == m) and onto == coprime
                    and crt == (coprime and volume), g.name + ": CRT")
            diagonal = True
            for L in g.lines:
                p = len(L)
                r = sum(slots[H, L] for H in family)
                size = len({(x,) * r for x in range(p)})
                diagonal &= size == p == p**r
                require(not crt or r >= 1, g.name + ": missing prime witness")
            ok = crt and diagonal
            require(ok == (coprime and volume and ti), g.name + ": family")
            all_primes = True
            for p, (counts, good) in sylow_data.items():
                # The domain is transitive, so each equivariant assignment
                # uses a single target label. Repeated labels stay distinct.
                actual = sum(counts[H] for H in family)
                expected = any(good[H] for H in family)
                require((actual > 0) == expected,
                        g.name + f": p={p} labelled target existence")
                all_primes &= actual > 0
                prime_tests += 1
                existence_pass += actual > 0
                existence_fail += actual == 0
            all_primes_pass += all_primes
            redundant_pass += all_primes and len(set(family)) < k
            require(not ok or all_primes,
                    g.name + ": TI Hall success missing assignment")
            if sum((coprime, volume, ti)) == 2:
                isolated.add(("coprime", "product", "TI")[
                    (coprime, volume, ti).index(False)])
            if k == max_labels and ok and any(g.norm[H] != g.G for H in family):
                proper_positive = True
            total += 1
            crt_pass += crt
            passed += ok
    if g.name in ("S3", "A4", "S3xC5"):
        require(proper_positive, g.name + ": no successful nonnormal family")
    require(existence_pass > 0 and existence_fail > 0 and redundant_pass > 0,
            g.name + ": missing positive/negative/redundant assignment control")
    # Named controls: squarefree order, nontrivial overlap, redundancy, and
    # the distinction between p-specific intersections and ordinary TI.
    if g.name == "S3":
        h2 = next(H for H in g.sub if len(H) == 2)
        h3 = next(H for H in g.sub if len(H) == 3)
        require(sylow_data[2][0][h2] == sylow_data[3][0][h3] == 1,
                "S3: squarefree proper-label assignment")
        require(sylow_data[2][0][h3] == sylow_data[3][0][h2] == 0,
                "S3: missing full-p label")
        require(sum(sylow_data[2][0][H] for H in (h2, h2)) == 2,
                "S3: distinct copies of redundant label")
    if g.name == "S4":
        require(all(sylow_data[2][0][H] == 0 for H in g.sub if len(H) == 8),
                "S4: overlapping Sylows have an assignment")
        h6 = next(H for H in g.sub if len(H) == 6)
        require(not g.ti[h6] and sylow_data[3][0][h6] == 1,
                "S4: p-specific TI distinction")
    print(f"{g.name}: subgroups={len(g.sub)+1} prime_order={len(g.lines)} "
          f"incidences={len(slots)} families={total} CRT={crt_pass} both={passed}")
    print(f"{g.name} Sylows: family-prime tests={prime_tests} "
          f"exist={existence_pass} fail={existence_fail} "
          f"all-primes={all_primes_pass} repeated-label positives={redundant_pass}")
    return isolated


def join_control(g):
    """Fixed vertices and edges only; the three colors cannot be interchanged."""
    P, Q = [H for H in g.sub if len(H) == 8][:2]
    L = next(H for H in g.lines if H <= P & Q)
    R = next(H for H in g.sub if len(H) == 3)
    V = {(0, 0, c) for c in g.cosets(g.norm[P])}
    V.update((color, j, c) for color in (1, 2)
             for j, H in enumerate((g.one, R)) for c in g.cosets(H))

    def act(x, v):
        i, j, c = v
        return i, j, g.left(x, c)

    def fixed(H):
        return {v for v in V if all(act(h, v) == v for h in H)}

    def sizes(W):
        return tuple(sum(v[0] == i for v in W) for i in range(3))

    def edges(W):
        return sum(v[0] != w[0] for v, w in combinations(W, 2))

    A, B, C = map(fixed, (P, Q, L))
    require(sizes(V) == (3, 32, 32) and sizes(A) == sizes(B) == (1, 0, 0)
            and not A & B and A | B <= C, "S4: distinct fixed vertices")
    require(sizes(C) == (3, 0, 0) and edges(C) == 0, "S4: shared involution")
    for H in g.conj[R]:
        D = fixed(H)
        require(sizes(D) == (0, 2, 2) and edges(D) == 4,
                "S4: expected complete bipartite graph K2,2")
        require(all({act(n, v) for v in D} == D for n in g.norm[H]),
                "S4: normalizer does not preserve fixed vertices")
    print("S4 join: colors=3,32,32; distinct 8-subgroup vertices; "
          "shared C2 fixes 3 vertices, 0 edges; C3 fixes K2,2")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-control", action="store_true")
    args = parser.parse_args()
    s3 = list(permutations(range(3)))
    s4 = list(permutations(range(4)))
    a4 = [x for x in s4 if sum(a > b for a, b in combinations(x, 2)) % 2 == 0]
    c4 = [tuple((i + j) % 4 for i in range(4)) for j in range(4)]
    s3c5 = [x + tuple(3 + (i + j) % 5 for i in range(5))
            for x in s3 for j in range(5)]
    isolated = set()
    for name, el, n, k in (("S3", s3, 6, 2), ("C4", c4, 3, 2),
                            ("A4", a4, 10, 2), ("S4", s4, 30, 2),
                            ("S3xC5", s3c5, 12, 3)):
        g = Group(name, el, n)
        isolated |= families(g, args.negative_control, k)
        if name == "S4":
            join_control(g)
    require(isolated == {"coprime", "product", "TI"}, "missing isolated failure")
    print("PASS: finite controls; isolated failures of coprimality, product and TI")


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
