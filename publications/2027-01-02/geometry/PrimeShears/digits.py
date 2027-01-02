#!/usr/bin/env python3
"""Sparse polynomial controls for Theorem 5.1; no formula for the top shift used."""
from itertools import product
from math import comb
import sys


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def plus(u, v):
    return tuple(i+j for i, j in zip(u, v))


def box(p, q, cap, h, bad):
    n = len(cap)
    units = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    y = [tuple(a-b for a, b in zip(cap, v)) for v in units]
    inside = lambda u: all(i <= j for i, j in zip(u, cap))
    high = [tuple(q*i for i in u) for u in units]
    high = [u for u in high if inside(u)]
    shifts = []
    changes = []
    for c in product(range(p), repeat=n):
        rule = dict.fromkeys(high, 1)
        rule.update((u, a) for u, a in zip(y, c) if a)

        def reduce_poly(raw):
            # The integer p is carried to f+g, not to zero. Degree increases.
            pending = dict(raw)
            out = {}
            while pending:
                u = min(pending, key=sum)
                a, b = divmod(pending.pop(u), p)
                if b:
                    out[u] = b
                if a and not bad:
                    for v, coeff in rule.items():
                        t = plus(u, v)
                        if inside(t):
                            pending[t] = pending.get(t, 0)+a*coeff
            return out

        def evaluate(index, H, t):
            # Substitute x_i(1+tH) into the entire integer relation, then
            # reduce in the box. Do not predict which powers will survive.
            raw = {}
            for alpha, coeff in rule.items():
                n_i = alpha[index]
                for m in range(n_i+1):
                    u = plus(alpha, tuple(m*x for x in H))
                    if not inside(u):
                        break
                    a = coeff * comb(n_i, m) * t**m
                    if a:
                        raw[u] = raw.get(u, 0) + a
            return reduce_poly(raw)

        need(evaluate(0, h, 0) == rule, "identity substitution")
        found = set()
        for t in range(p):
            val = evaluate(0, h, t)
            found.add(val.pop(cap, 0))
            need(val == rule, "shift below top")
        need(found == set(range(p)), "lost a socle shift")
        shifts.append(len(found))
        # Test several additional nonlinear tangent-identity substitutions.
        for i, j, t in product(range(n), range(n), range(1, p)):
            val = evaluate(i, units[j], t)
            need(tuple(val.get(u, 0) for u in y) == c, "changed a label")
            changes.append(1)
    print(f"p={p} q={q} box={cap}: {len(shifts)} labels, "
          f"{sum(shifts)} top shifts, {sum(changes)} nonlinear tests")


def main():
    bad = sys.argv[1:] == ["--negative-control"]
    need(bad or not sys.argv[1:], "usage: python3 -I -B digits.py [--negative-control]")
    box(2, 8, (24, 4), (0, 2), bad)
    box(2, 16, (64, 4, 6), (0, 2, 3), bad)
    box(3, 243, (972, 366), (0, 41), bad)
    need(not bad, "unexpected pass with carry dropped")
    print("PASS: direct sparse substitution and integral carries")


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        sys.exit("FAIL: " + str(exc))
