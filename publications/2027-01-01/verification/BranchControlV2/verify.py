#!/usr/bin/env python3
"""Finite replay for BranchControlV2, especially Sections 6--7.

Run: python3 -I -B verify.py
Only Python's standard library is needed. No randomness, dependencies,
network access, or input files. The checks are finite combinatorial and
linear-algebra checks, not a formalization of the geometric theorems.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial, isqrt
import sys


class VerificationError(Exception):
    pass


def require(ok, message):
    if not ok:
        raise VerificationError(message)


def set_bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def closure(n, edges):
    reach = [[i == j for j in range(n)] for i in range(n)]
    for i, j in edges:
        reach[i][j] = True
    for k in range(n):
        for i in range(n):
            for j in range(n):
                reach[i][j] |= reach[i][k] and reach[k][j]
    require(all(reach[0]), "poset has no general point")
    require(all(not (reach[i][j] and reach[j][i])
                for i in range(n) for j in range(i + 1, n)), "cycle")
    return [(i, j) for i in range(n) for j in range(n)
            if i != j and reach[i][j]]


def support_criterion(r, masks, order, source):
    """Theorem 7.1: independent of the profile search below."""
    n = len(masks)
    if not source:
        return all(x == masks[0] or x.bit_count() >= r - 1 for x in masks)
    for a in range(r):
        absent = {i for i in range(n) if not (masks[i] >> a & 1)}
        while absent:
            component = {min(absent)}
            while True:
                extra = {j for i, j in order
                         if i in component and j in absent}
                extra |= {i for i, j in order
                          if j in component and i in absent}
                if extra <= component:
                    break
                component |= extra
            absent -= component
            low = {masks[i] for i in component
                   if masks[i].bit_count() <= r - 2}
            if len(low) > 1:
                return False
    return True


def check_profile(r, vectors, masks, order, source):
    """Check actual lengths, including congruence and every comparison."""
    require(all(len(v) == r and all(isinstance(x, int) and x >= 0 for x in v)
                for v in vectors), "invalid length vector")
    require(all(sum(1 << j for j, x in enumerate(v) if x) == m
                for v, m in zip(vectors, masks)), "wrong support")
    require(len({sum(v) % (r - 1) for v in vectors}) == 1, "wrong congruence")
    for a, b in order:
        loss = tuple((vectors[a][j] - vectors[b][j]) *
                     (1 if source else -1) for j in range(r))
        # Independent inversion of the co-singleton generator matrix.
        total = sum(loss)
        require(total % (r - 1) == 0, "non-integral jump")
        b_total = total // (r - 1)
        coeff = [b_total - x for x in loss]
        require(all(x >= 0 for x in coeff), "jump outside co-singleton cone")
        require(all(sum(coeff[j] for j in range(r) if i != j) == loss[i]
                    for i in range(r)), "jump reconstruction failed")


class ProfileSearch:
    """Exhaustive bounded CSP; does NOT call support_criterion.

    Enumerate v_i in [0,2r], and interpret actual lengths as (r-1)*v.
    Allowed specialization pairs are found using integer eta coordinates,
    not connected components. Bitsets and arc consistency prune the search.
    """
    def __init__(self, r, source):
        self.r = r
        self.source = source
        self.vectors = list(product(range(2 * r + 1), repeat=r))
        n = len(self.vectors)
        all_bits = (1 << n) - 1
        etas = [tuple(((r - 1) * x - sum(v)) * (1 if source else -1)
                      for x in v) for v in self.vectors]
        self.by_support = [0] * (1 << r)
        # Precompute each coordinate's ge/le threshold sets, then intersect.
        thresholds = []
        for j in range(r):
            values = sorted({w[j] for w in etas})
            exact = dict.fromkeys(values, 0)
            for i, w in enumerate(etas):
                exact[w[j]] |= 1 << i
            ge, le = {}, {}
            running = 0
            for v in values:
                running |= exact[v]
                le[v] = running
            running = 0
            for v in reversed(values):
                running |= exact[v]
                ge[v] = running
            thresholds.append((ge, le))
        self.next_masks, self.prev_masks = [], []
        for i, (v, w) in enumerate(zip(self.vectors, etas)):
            supp = sum(1 << j for j, x in enumerate(v) if x)
            self.by_support[supp] |= 1 << i
            next_mask = prev_mask = all_bits
            for j in range(r):
                next_mask &= thresholds[j][0][w[j]]
                prev_mask &= thresholds[j][1][w[j]]
            self.next_masks.append(next_mask)
            self.prev_masks.append(prev_mask)

    @lru_cache(maxsize=16384)
    def union(self, domain, forward):
        table = self.next_masks if forward else self.prev_masks
        out = 0
        for i in set_bits(domain):
            out |= table[i]
        return out

    def solve(self, masks, order):
        domains = tuple(self.by_support[m] for m in masks)

        def search(ds):
            ds = list(ds)
            changed = True
            while changed:
                changed = False
                for a, b in order:
                    nb = ds[b] & self.union(ds[a], True)
                    if not nb:
                        return None
                    na = ds[a] & self.union(nb, False)
                    if not na:
                        return None
                    changed |= na != ds[a] or nb != ds[b]
                    ds[a], ds[b] = na, nb
            if all(d.bit_count() == 1 for d in ds):
                return [tuple((self.r - 1) * x for x in self.vectors[
                    d.bit_length() - 1]) for d in ds]
            p = min((i for i in range(len(ds)) if ds[i].bit_count() > 1),
                    key=lambda i: ds[i].bit_count())
            for v in set_bits(ds[p]):
                trial = ds.copy()
                trial[p] = 1 << v
                answer = search(trial)
                if answer is not None:
                    return answer
            return None

        return search(domains)


POSETS = (
    ("chain3", 3, ((0, 1), (1, 2))),
    ("fork3", 3, ((0, 1), (0, 2))),
    ("diamond4", 4, ((0, 1), (0, 2), (1, 3), (2, 3))),
    ("star4", 4, ((0, 1), (0, 2), (0, 3))),
    ("bridge5", 5, ((0, 1), (0, 2), (1, 3), (2, 3), (2, 4))),
)


def exhaustive_supports():
    for r in (3, 4):
        for source in (True, False):
            solver = ProfileSearch(r, source)
            for name, n, edges in POSETS:
                order = closure(n, edges)
                upsets = [m for m in range(1 << n)
                          if all(not (m >> a & 1) or (m >> b & 1)
                                 for a, b in order)]
                sets = [(1 << n) - 1 - m for m in upsets] if source else upsets
                count = accepted = representatives = 0
                # Every labeled support map is represented up to permutation
                # of branches. Multiplicities count all labeled assignments.
                for branches in combinations_with_replacement(sorted(sets), r):
                    masks = [sum(1 << j for j, m in enumerate(branches)
                                 if m >> i & 1) for i in range(n)]
                    multiplicity = factorial(r)
                    for b in set(branches):
                        multiplicity //= factorial(branches.count(b))
                    criterion = support_criterion(r, masks, order, source)
                    witness = solver.solve(masks, order)
                    require(criterion == (witness is not None),
                            f"support/CSP mismatch: {r=} {source=} {name=} {masks=}")
                    if witness is not None:
                        check_profile(r, witness, masks, order, source)
                        accepted += multiplicity
                    count += multiplicity
                    representatives += 1
                require(count == len(sets) ** r, "orbit accounting")
                print(f"support r={r} {'source' if source else 'target'} "
                      f"{name}: {accepted}/{count} feasible; "
                      f"{representatives} branch-permutation representatives")
            # Drop the method cache before constructing a larger search.
            solver.union.cache_clear()


def mod_rank(rows, p):
    """Exact rank by row reduction in the prime field F_p."""
    if not rows:
        return 0
    a = [[v % p for v in row] for row in rows]
    n = len(a[0])
    require(all(len(row) == n for row in a), "ragged matrix")
    h = 0
    for j in range(n):
        pivot = next((i for i in range(h, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[h], a[pivot] = a[pivot], a[h]
        lead = a[h]
        inv = pow(lead[j], -1, p)
        lead[j:] = [(v * inv) % p for v in lead[j:]]
        for i in range(h + 1, len(a)):
            x = a[i][j]
            if x:
                a[i][j:] = [(u - x * v) % p for u, v in
                             zip(a[i][j:], lead[j:])]
        h += 1
        if h == len(a):
            break
    return h


def flag_replay(lengths, L, corrupt=False):
    """Construct actual B_i matrices over F_1009.

    A full modular-rank lower bound also certifies that minor nonzero over
    Q for the integer Vandermonde model. The upper bounds follow from the
    displayed zero-coordinate blocks, not from numerical tolerances.
    """
    p = 1009
    require(all(p % d for d in range(2, isqrt(p) + 1)), "non-prime modulus")
    r = len(lengths[0])
    require(all((L - sum(v)) % (r - 1) == 0 for v in lengths),
            "flag integrality")
    ks = [tuple(x + (L - sum(v)) // (r - 1) for x in v)
          for v in lengths]
    require(all(k >= 0 for row in ks for k in row), "negative flag length")
    cap = [max(row[j] for row in ks) for j in range(r)]
    starts = [sum(cap[:j]) for j in range(r)]
    m = sum(cap)
    require(0 < L < p and m < p, "Vandermonde field too small")
    ts = list(range(1, m + 1))
    if corrupt:
        # At a neutral point, duplicate columns from two different blocks
        # that lie together in some omitted-branch sum.
        ts[starts[1]] = ts[starts[0]]
    F = [[pow(t, a, p) for t in ts] for a in range(L)]
    fixed_rows = [[-x for x in row] +
                  [int(a == b) for b in range(L)]
                  for a, row in enumerate(F)]
    count = 0
    for v, k in zip(lengths, ks):
        require(all(sum(k[j] for j in range(r) if j != i) == L - v[i]
                    for i in range(r)), "flag capacity identity")
        matrices = []
        for i in range(r):
            omitted = {starts[j] + a for j in range(r) if j != i
                       for a in range(k[j])}
            rows = [[int(a == b) for b in range(m + L)]
                    for a in range(m) if a not in omitted] + fixed_rows
            matrices.append(rows)
            rank = mod_rank(rows, p)
            rank_U = mod_rank([row[:m] for row in rows], p)
            require(rank_U == m, "flag projection is not injective on U")
            require(rank - rank_U == v[i], "branch defect rank mismatch")
            require(rank == m + L - len(omitted), "wrong kernel dimension")
            count += 1
        joint = [row for mat in matrices for row in mat]
        require(mod_rank(joint, p) == m + L, "combined map not injective")
        # Direct computation of pure-branch subspaces of the joint image.
        pure = []
        for i in range(r):
            other = [row for j, mat in enumerate(matrices) if j != i
                     for row in mat]
            pure.append(m + L - mod_rank(other, p))
        require(tuple(pure) == k, "pure-branch dimensions mismatch")
        require(sum(pure) <= m + L, "pure subspaces cannot be independent")
        common = m + L - sum(pure)
        require(all(mod_rank(mat, p) == pure[i] + common
                    for i, mat in enumerate(matrices)), "not diagonal plus pure")
    return count


def switch_replay():
    """Check the two moving-end switch gates by row ranks in F_3."""
    p = 3
    count = active = 0
    for f, g in product(product(range(p), repeat=2), repeat=2):
        # T_n(u,phi)=u*g-phi*f, phi a 2x2 matrix.
        tn = [[g[i]] + [(-f[j] if i == a else 0)
                         for a in range(2) for j in range(2)]
              for i in range(2)]
        # T_a(u,psi)=(u*f,u-psi*g).
        ta = [[f[0], 0, 0], [f[1], 0, 0], [1, -g[0], -g[1]]]
        read_n = mod_rank(tn + [[1, 0, 0, 0, 0]], p) - mod_rank(tn, p)
        read_a = mod_rank(ta + [[1, 0, 0]], p) - mod_rank(ta, p)
        expected = int(not any(f) and any(g))
        require((read_a, read_n) == (expected, 1 - expected),
                "switch truth table mismatch")
        count += 1
        active += expected
    print(f"switch gates: {count} field-valued pairs, {active} active")


def flag_and_counterexamples():
    # root full; two isolated singleton fibers and a neutral fiber.
    # These are genuine integer lengths, not just support masks.
    lengths = [(2, 2, 2), (2, 0, 0), (0, 2, 0), (0, 0, 0)]
    order = closure(4, ((0, 1), (0, 2), (0, 3)))
    check_profile(3, lengths, [7, 1, 2, 0], order, True)
    count = flag_replay(lengths, 6)
    # r=4, nonzero congruence class (sigma is 1 mod 3).
    lengths4 = [(4, 4, 4, 4), (4, 1, 1, 1), (1, 4, 1, 1)]
    order4 = closure(3, ((0, 1), (0, 2)))
    check_profile(4, lengths4, [15, 15, 15], order4, True)
    count += flag_replay(lengths4, 19)
    print(f"flag matrices: {count} branch ranks and 7 joint/pure decompositions")
    # Forbidden by connectedness, but each branch presence is open.
    masks = [6, 2, 4]
    fork = closure(3, ((0, 1), (0, 2)))
    require(not support_criterion(3, masks, fork, True), "connected obstruction missed")
    search = ProfileSearch(3, True)
    require(search.solve(masks, fork) is None, "forbidden support got a bounded witness")
    search.union.cache_clear()
    # Fixed target cannot switch on only a single branch from empty support.
    target = ProfileSearch(3, False)
    require(target.solve([0, 1], [(0, 1)]) is None, "single jump was admitted")
    target.union.cache_clear()
    # Deliberately tamper with the concrete flag representation.
    try:
        flag_replay(lengths, 6, corrupt=True)
    except VerificationError as e:
        require(str(e) == "flag projection is not injective on U",
                f"wrong corruption failure: {e}")
    else:
        raise VerificationError("corrupted flag unexpectedly passed")
    # Corrupt an integer jump as well, retaining its congruence.
    try:
        check_profile(3, [(2, 2, 2), (0, 2, 2)], [7, 6], [(0, 1)], True)
    except VerificationError as e:
        require(str(e) == "jump outside co-singleton cone", "wrong jump failure")
    else:
        raise VerificationError("single-branch loss unexpectedly passed")
    print("negative cases: connectedness, single-branch jump, corrupted flag, corrupted profile")


def main():
    if sys.argv[1:] == ["--negative-fixture"]:
        flag_replay([(2, 2, 2), (0, 0, 0)], 6, corrupt=True)
        raise VerificationError("negative fixture unexpectedly passed")
    require(not sys.argv[1:], "usage: python3 -I -B verify.py [--negative-fixture]")
    print("BranchControlV2: finite exact replay")
    print("paper sha256: e2c7024510a5291da7f502cb244e15e71b31084abd6f573b62be00851ddfd2b3")
    exhaustive_supports()
    switch_replay()
    flag_and_counterexamples()
    print("PASS: all finite checks; not an algebraic-geometric proof checker")


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)
