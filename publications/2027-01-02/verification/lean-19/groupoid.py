"""Finite models for simultaneous component alignment, eq:loop and eq:res.

For C6=<g> use the cyclic degree-two model A^g / N_g A. On A_p=F_p^4,
g acts through the complement, and the C_p generator is g^(6/p).
Restriction keeps a fixed representative; transfer takes the complement
norm. We check these models, not their identification with group cohomology.

Over each lower object use a separate affine chart. Compute upper components
by graph traversal, then compare them to images of loops at the base.
No spaces, Postnikov tower, or arbitrary groups are simulated.
"""
from itertools import product
import sys


PRIMES = (2, 3)
ZERO = (0, 0, 0, 0)
WEIGHTS = (-1, 2)  # (-1)*3 + 2*2 = 1


def require(test, reason):
    if not test:
        raise SystemExit(reason)


def vectors(p):
    return tuple(product(range(p), repeat=4))


def add(p, x, y):
    return tuple((a + b) % p for a, b in zip(x, y))


def mul(p, n, x):
    return tuple(n * a % p for a in x)


def move(p, x, power):
    a, b, c, d = x
    for _ in range(power % (6 // p)):
        if p == 2:
            c, d = d, (c + d) % 2
        else:
            c, d = -c % 3, -d % 3
    return a, b, c, d


def norm(p, x, step, size):
    total = ZERO
    for i in range(size):
        total = add(p, total, move(p, x, step * i))
    return total


def combine(x, y):
    return tuple(add(p, a, b) for p, a, b in zip(PRIMES, x, y))


def cyclic_model():
    module = tuple(product(*(vectors(p) for p in PRIMES)))

    def cycles(step):
        return {x for x in module if all(move(p, a, step) == a
                                         for p, a in zip(PRIMES, x))}

    def trace(x, step, size):
        return tuple(norm(p, a, step, size) for p, a in zip(PRIMES, x))

    fixed = cycles(1)
    require({trace(x, 1, 6) for x in module} == {(ZERO, ZERO)},
            "global norm does not vanish")
    transfers = []
    for i, p in enumerate(PRIMES):
        q = 6 // p
        local = cycles(q)
        norms = {trace(x, q, p) for x in module}
        require(norms == {x for x in local if x[i] == ZERO},
                "projection kernel is not the local norm image")
        table = {}
        for x in local:
            t = trace(x, p, q)
            require(t in fixed and table.setdefault(x[i], t) == t,
                    "complement norm does not descend")
            require(t[1 - i] == ZERO, "nonzero cross restriction")
        require(set(table) == set(vectors(p)), "local labels incomplete")
        transfers.append(table)
    require(sum(w * (6 // p) for p, w in zip(PRIMES, WEIGHTS)) == 1,
            "invalid weights")
    return fixed, transfers


def components(edges):
    seen = {}
    for root in edges:
        if root in seen:
            continue
        stack = [root]
        seen[root] = root
        while stack:
            x = stack.pop()
            for y in edges[x]:
                require(x in edges[y], "no reverse upper edge")
                if y not in seen:
                    seen[y] = root
                    stack.append(y)
    return seen


def inspect_factor(p, weight, negative):
    q = 6 // p
    objects = range(q + 1)  # 0 fixed; 1,...,q cyclically permuted
    labels = vectors(p)
    for a in labels:
        for i in range(q):
            require(move(p, move(p, a, i), 1) == move(p, a, i + 1),
                    "generator power mismatch")
        for b in labels:
            require(move(p, add(p, a, b), 1) == add(p, move(p, a, 1), move(p, b, 1)),
                    "coefficient action is not additive")
    lifts = tuple(product(objects, labels))
    shifts = tuple(x for x in labels if x[0] == 0 and (p == 2 or x[3] == 0))
    # Each x -> y has arrows (s,k) in shifts x F_p, with additive
    # composition. The k-coordinate is a nontrivial invisible kernel.
    arrows = tuple(product(shifts, range(p)))
    bias = [ZERO] + [tuple(int(j == i) for j in range(4)) for i in range(q)]

    def label(x, y, arrow):
        return add(p, arrow[0], add(p, bias[y], mul(p, -1, bias[x])))

    def deck(point):
        x, a = point
        y = 0 if not x else 1 + x % q
        return y, add(p, bias[y], move(p, add(p, a, mul(p, -1, bias[x])), p))

    # Build all lifted edges before computing any base loop image.
    edges = {v: set() for v in lifts}
    for x, y in product(objects, repeat=2):
        for arrow in arrows:
            k = label(x, y, arrow)
            for a in labels:
                edges[x, a].add((y, add(p, a, k)))
    comp = components(edges)
    for v in lifts:
        require({deck(w) for w in edges[v]} == edges[deck(v)],
                "deck action does not preserve upper arrows")
        w = v
        for _ in range(q):
            w = deck(w)
        require(w == v, "deck period")
    require(all(deck((0, a)) == (0, move(p, a, p)) for a in labels),
            "deck action not linear at origin")
    require(any(deck((x, ZERO))[1] != ZERO for x in objects),
            "all chart biases trivial")

    # Verify additive labels on composable arrows, including changes of chart.
    for x, y, z in product(objects, repeat=3):
        for (s, k), (t, h) in product(arrows, repeat=2):
            composite = (add(p, s, t), (k + h) % p)
            require(composite in arrows and label(x, z, composite) ==
                    add(p, label(x, y, (s, k)), label(y, z, (t, h))),
                    "label cocycle")
    loops = {label(0, 0, arrow) for arrow in arrows}
    require(1 < len(loops) < len(arrows) and
            {move(p, j, p) for j in loops} == loops, "loop image or stability")
    for a, b in product(labels, repeat=2):
        require((comp[0, a] == comp[0, b]) ==
                (add(p, b, mul(p, -1, a)) in loops), "loop criterion")

    rows = []
    stable, moving = set(), 0
    for x, t in lifts:
        target = (x, t)
        # Transport with one particular lower arrow. The negative fixture
        # incorrectly identifies the two affine charts without transport.
        a = t if negative else add(p, t, label(x, 0, (ZERO, 0)))
        require(comp[target] == comp[0, a],
                "FAIL: ignoring the chart shift changes the upper component")
        reached = {b for b in labels if comp[0, b] == comp[target]}
        require(reached == {add(p, a, j) for j in loops},
                "wrong set of representatives over the base")
        invariant = comp[deck(target)] == comp[target]
        require(invariant == ({move(p, b, p) for b in reached} == reached),
                "component invariance mismatch")
        if not invariant:
            require(not any(move(p, b, p) == b for b in reached),
                    "a noninvariant component contains a fixed representative")
            continue
        stable.add(comp[target])
        for i in range(q):
            delta = add(p, move(p, a, i * p), mul(p, -1, a))
            require(delta in loops, "invariance did not produce a loop shift")
        average = mul(p, weight, norm(p, a, p, q))
        require(average in reached and move(p, average, p) == average,
                "averaging failed")
        moving += int(deck(target) != target and average != a and average != ZERO)
        rows.append((target, a, average))
    require(moving and (p != 3 or len(rows) < len(lifts)), "degenerate targets")
    print(f"PASS p={p}: {len(lifts)} lifts, {len(loops)} loop labels, "
          f"{len(stable)}/{len(set(comp.values()))} invariant components, "
          f"{moving} moving targets with changed nonzero average")
    return rows, edges


def main(negative):
    fixed, transfers = cyclic_model()
    data = [inspect_factor(p, w, negative) for p, w in zip(PRIMES, WEIGHTS)]
    count, images = 0, set()
    for row in product(*(rows for rows, _ in data)):
        result = (ZERO, ZERO)
        for i, (_, a, _) in enumerate(row):
            term = tuple(mul(p, WEIGHTS[i], x)
                         for p, x in zip(PRIMES, transfers[i][a]))
            result = combine(result, term)
        require(result in fixed, "not a global class")
        for i, (target, _, average) in enumerate(row):
            require(result[i] == average and (0, result[i]) in data[i][1][target],
                    "no direct upper arrow to the weighted global restriction")
        count += 1
        images.add(result)
    require(images == fixed, "not all global classes encountered")
    print(f"PASS C6: {count} invariant target pairs aligned via direct arrows; "
          f"{len(images)} global classes")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--negative-control"]):
        raise SystemExit("usage: groupoid.py [--negative-control]")
    main(bool(sys.argv[1:]))
