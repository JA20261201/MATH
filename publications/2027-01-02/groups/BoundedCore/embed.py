#!/usr/bin/env python3
"""Finite F2 checks of paired-map embedding inequalities and clipping.

Directly enumerate pairs of injective linear intertwiners in canonical
coordinates (ambient w <= 3). Separately compare the minimal triples
to their parametrization and test clipping for cores of small dimensions.
These finite checks are not substitutes for the arbitrary-field proof.
"""
import argparse
import itertools
import sys
from functools import lru_cache


def require(condition, message):
    if not condition:
        raise ValueError(message)


@lru_cache(maxsize=None)
def injections(w, d):
    """Ordered independent columns over F2, encoded by bit masks."""
    if d == 0:
        return ((),)
    out = []

    def visit(cols, span):
        if len(cols) == d:
            out.append(cols)
            return
        for v in range(1, 1 << w):
            if v not in span:
                visit(cols + (v,), span | {v ^ x for x in span})

    visit((), {0})
    return tuple(out)


def direct(w, P, Z, a, b, i, z):
    """Existence of actual paired injective intertwiners.

    Canonical ambient pi maps the first P A-coordinates onto B
    coordinates Z,...,Z+P-1; q maps the first Z B-coordinates
    onto A coordinates P,...,P+Z-1. Use the analogous source maps.
    Test both intertwining equations on all source basis vectors.
    """
    p_mask = (1 << P) - 1
    q_mask = (1 << Z) - 1
    for A in injections(w, a):
        images = tuple((x & p_mask) << Z for x in A)
        if any(images[i:]):
            continue
        for B in injections(w, b):
            if images[:i] != B[z:z+i]:
                continue
            q_images = tuple((y & q_mask) << P for y in B)
            if q_images[:z] == A[i:i+z] and not any(q_images[z:]):
                return True
    return False


def allowed(P, Z, H, a, b, i, z):
    return P >= i and Z >= z and Z + H >= a - i and P + H >= b - z


def signatures(a, b):
    return ((i, z) for i in range(min(a, b) + 1)
            for z in range(min(a, b) - i + 1))


def check_embeddings():
    n = yes = 0
    for w in range(4):
        for P in range(w+1):
            for Z in range(w-P+1):
                H = w-P-Z
                for a in range(4):
                    for b in range(4):
                        for i, z in signatures(a, b):
                            actual = direct(w, P, Z, a, b, i, z)
                            expected = allowed(P, Z, H, a, b, i, z)
                            require(actual == expected,
                                    'embedding mismatch: ' + str((w,P,Z,a,b,i,z)))
                            n += 1
                            yes += actual
    return n, yes


def check_minima():
    cases = minima = trials = 0
    for a, b in itertools.product(range(5), repeat=2):
        cap = a+b
        for i, z in signatures(a,b):
            # A feasible triple is minimal iff no single permitted
            # coordinate decrement is feasible, by upward closure.
            actual = set()
            for P, Z, H in itertools.product(range(cap+3), repeat=3):
                feasible = allowed(P,Z,H,a,b,i,z)
                clipped = allowed(min(P,cap),min(Z,cap),min(H,cap),a,b,i,z)
                require(feasible == clipped, 'clipping mismatch')
                trials += 1
                if feasible and not any(
                    x >= 0 and y >= 0 and h >= 0 and allowed(x,y,h,a,b,i,z)
                    for x,y,h in ((P-1,Z,H),(P,Z-1,H),(P,Z,H-1))
                ):
                    actual.add((P,Z,H))
            expected = {
                (i+max(0,b-i-z-H),z+max(0,a-i-z-H),H)
                for H in range(max(a-i-z,b-i-z)+1)
            }
            require(actual == expected, 'minimal triples mismatch: ' + str((a,b,i,z)))
            require(all(sum(t) <= cap for t in actual), 'total bound mismatch')
            minima += len(actual)
            cases += 1
    return cases, minima, trials


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--negative-control', action='store_true')
    if parser.parse_args().negative_control:
        # False claim: the rank-one pi source embeds into the zero-map
        # ambient pair on two one-dimensional spaces.
        require(direct(1,0,0,1,1,1,0),
                'negative control: rank-one pi cannot embed in a zero-map pair')
        sys.exit(2)
    n, yes = check_embeddings()
    print('PASS F2 embeddings: %d comparisons (%d possible, %d impossible)' %
          (n, yes, n-yes))
    cases, minima, trials = check_minima()
    print('PASS %d core signatures, %d minimal triples, %d clipping comparisons' %
          (cases, minima, trials))


if __name__ == '__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' % error)
