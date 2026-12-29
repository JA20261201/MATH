#!/usr/bin/env python3
"""Exact finite diagnostics for Cycle20-Truncated-Extension.md (stdlib only).

Usage: python3 -I check_cycle20_truncated.py [m ...]
Each positive integer m constructs the specified sparse four-tensor over a
3^m-letter alphabet. The arbitrary-m and arbitrary-integral-lift statements
are written theorems, not assertions inferred from these finite runs.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm
import argparse


def inverse_data(matrix):
    """Exact determinant and denominator lcm of the inverse, or fail if singular."""
    n = len(matrix)
    a = [[Fraction(v) for v in row] + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    det = Fraction(1)
    for j in range(n):
        pivot = next(i for i in range(j, n) if a[i][j])
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            det = -det
        pivot_value = a[j][j]
        det *= pivot_value
        a[j] = [v / pivot_value for v in a[j]]
        for i in range(n):
            f = a[i][j]
            if i != j and f:
                a[i] = [v - f*w for v, w in zip(a[i], a[j])]
    return abs(det), lcm(*(a[i][j].denominator for i in range(n)
                           for j in range(n, 2*n)))


def column_structure(words, left, right):
    cols = defaultdict(dict)
    for word, v in words.items():
        row = tuple(word[j] for j in left)
        col = tuple(word[j] for j in right)
        assert row not in cols[col]
        cols[col][row] = v
    reps = Counter()
    for col in cols.values():
        rows = tuple(sorted(col))
        if len(rows) == 1:
            assert col[rows[0]] == 2
        else:
            assert len(rows) == 2 and set(col.values()) == {-1, 1}
        reps[rows] += 1
    # Distinct representatives are linearly independent, not merely different:
    # their supports are disjoint. Every doubleton has two proportional columns.
    rows_seen = set()
    for rows, copies in reps.items():
        assert copies == len(rows)
        assert rows_seen.isdisjoint(rows)
        rows_seen.update(rows)
    signed_pairs = [rows for rows in reps if len(rows) == 2]
    assert len(signed_pairs) == 3
    return len(reps), rows_seen, signed_pairs


def seven_core_checks(words):
    u, v, w = (1, 1, 0), (0, 1, 1), (1, 0, 1)
    for x, y, z, d in product(range(3), repeat=4):
        i, j, k = x, (y+2) % 3, (z+1) % 3
        four = 1 - u[i]*v[j]*w[k] - v[i]*w[j]*u[k] - w[i]*u[j]*v[k]
        value = (1, -1, 0)[d]*four + (-1, 1, 2)[d]*(i == j == k)
        assert value == words.get((x, y, z, d), 0)


def run(m):
    q = 3**m
    @lru_cache(maxsize=None)
    def add(a, b, sign=1):
        # Base-three encoding of coordinates in the chosen F3-basis.
        value, power = 0, 1
        while a or b:
            value += power * (((a % 3) + sign*(b % 3)) % 3)
            a, b, power = a//3, b//3, 3*power
        return value

    def bitword(a):
        while a:
            if a % 3 == 2:
                return False
            a //= 3
        return True

    words = {}
    def insert(word, v):
        assert word not in words
        words[word] = v

    for x, y in product(range(3), repeat=2):
        z, d = (2*x-y) % 3, (x-y) % 3
        if d == 2:
            insert((x, y, z, d), 2)
        else:
            insert((x, y, z, d), 1)
            insert((x, y, z, 1-d), -1)
    seven_core_checks(words)
    exterior = set()
    for i in range(1, m):
        h = 3**i
        slopes = [a for a in range(h) if bitword(a)]
        assert len(slopes) == 2**i
        for coset in (h, 2*h):
            for x, a in product(range(coset, coset+h), slopes):
                y, z, d = add(x, a), add(x, a, -1), add(0, a, -1)
                assert (z, d) == (add(x, add(x, y, -1)), add(x, y, -1))
                assert x >= 3 and y >= 3 and z >= 3
                assert (x, y, z) not in exterior
                exterior.add((x, y, z))
                insert((x, y, z, d), 2)
    t = len(exterior)
    assert t == 2*(6**m-6)//5
    r = 6+t
    assert len(words) == 15+t

    # Compare the three balanced cuts in both orientations.
    ab, ac, bc = (0, 1), (0, 2), (1, 2)
    images = {}
    ranks = []
    for left, right in ((ab, (2, 3)), (ac, (1, 3)), (bc, (0, 3))):
        for a, b in ((left, right), (right, left)):
            rk, supports, doubles = column_structure(words, a, b)
            assert rk == r
            ranks.append(rk)
            images[a] = (supports, doubles)

    # Reconstruct all admissible triples from the three pair images, *not*
    # from the list used in the construction. Every other triple supplies its
    # own unit annihilator row; we count them without allocating a q^3 matrix.
    ac_by_x, bc_by_y = defaultdict(set), defaultdict(set)
    for x, z in images[ac][0]:
        ac_by_x[x].add(z)
    for y, z in images[bc][0]:
        bc_by_y[y].add(z)
    allowed = {(x, y, z) for x, y in images[ab][0]
               for z in ac_by_x[x] & bc_by_y[y]}
    core = set(product(range(3), repeat=3))
    assert allowed == core | exterior and core.isdisjoint(exterior)

    # Each divided exterior singleton column can affect a core annihilator at
    # order 2 modulo 4. On a core cycle its variable has two external letters
    # and one core letter and is therefore a unit-zero variable modulo 2.
    mixed_zeros = 0
    for pair in (ab, ac, bc):
        missing, = set(range(3)) - set(pair)
        exterior_rows = {tuple(v[j] for j in pair) for v in exterior}
        assert len(exterior_rows) == t
        for row in exterior_rows:
            assert row in images[pair][0] and min(row) >= 3
            for u in range(3):
                v = [None, None, None]
                v[missing] = u
                v[pair[0]], v[pair[1]] = row
                assert tuple(v) not in allowed
                mixed_zeros += 1
    assert mixed_zeros == 9*t

    # A doubleton signed pair imposes v_left+v_right=0 for each unused letter.
    graph = {v: set() for v in allowed}
    for pair in (ab, ac, bc):
        missing, = set(range(3)) - set(pair)
        for lo, hi in images[pair][1]:
            for letter in range(q):
                def place(p):
                    xyz = [None, None, None]
                    xyz[missing] = letter
                    xyz[pair[0]], xyz[pair[1]] = p
                    return tuple(xyz)
                u, v = place(lo), place(hi)
                assert (u in allowed) == (v in allowed)
                if u in allowed:
                    assert u in core and v in core and u != v
                    graph[u].add(v)
                    graph[v].add(u)

    # Non-isolated components reconstruct the central 23x23 minor.
    unseen = set(graph)
    minor_edges, minor_cols = [], []
    signature, bipartite = Counter(), 0
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        frontier, color, tree, comp = [start], {start: 0}, [], []
        is_bip = True
        while frontier:
            u = frontier.pop()
            comp.append(u)
            for v in sorted(graph[u]):
                if v not in color:
                    unseen.remove(v)
                    color[v] = 1-color[u]
                    frontier.append(v)
                    tree.append((u, v))
                elif color[v] == color[u]:
                    is_bip = False
        edges = {(u, v) for u in comp for v in graph[u] if u < v}
        signature[(len(comp), len(edges), is_bip)] += 1
        bipartite += int(is_bip)
        if len(comp) > 1:
            if is_bip:
                minor_edges.extend(tree)
                minor_cols.extend(v for v in sorted(comp) if v != start)
            else:
                minor_edges.extend(sorted(edges))
                minor_cols.extend(sorted(comp))
    assert signature == {(6, 9, True): 1, (3, 3, False): 6,
                         (1, 0, True): 3+t}
    assert bipartite == 4+t
    assert len(minor_edges) == len(minor_cols) == 23
    d = [[int(v in edge) for v in minor_cols] for edge in minor_edges]
    det, denominator = inverse_data(d)
    assert det == 64 and denominator == 2
    order = q**3 - len(allowed) + len(d)
    assert order == q**3 - (4+t)

    # Check the exact residual norm against the original array (including
    # unretained words) by its inner product; iterate its finite support.
    dot_with_target = sum(v for (x, y, z, d), v in words.items()
                          if z == add(x, add(x, y, -1)) and d == add(x, y, -1))
    energy = sum(v*v for v in words.values()) + 4*q*q - 4*dot_with_target
    assert energy == 4*(q*q-r)
    print(f"m={m} q={q} t={t} six-cut-ranks={ranks} "
          f"admissible-triples={len(allowed)} dimP={bipartite} "
          f"minor-order={order} abs-det={det} inverse-lcm={denominator} "
          f"q2-mixed-zero-variables-with-cut-labels={mixed_zeros} energy={energy} "
          f"four-way-zero-lift-rank-by-theorem={r+1}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, nargs="*", default=[1, 2, 3])
    for n in parser.parse_args().m:
        if n < 1:
            parser.error("m must be positive")
        run(n)

