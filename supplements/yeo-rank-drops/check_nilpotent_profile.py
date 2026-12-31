"""Exact finite test of the weaker full-torsion bound and equality cases.
This is not a proof of the weighted-exponent bound or the universal theorem.
"""
from itertools import product, combinations
from math import gcd

PAIRS = tuple(combinations(range(3), 2))

def det(a):
    return a[0]*(a[4]*a[8]-a[5]*a[7])-a[1]*(a[3]*a[8]-a[5]*a[6])+a[2]*(a[3]*a[7]-a[4]*a[6])

def rank_torsion(a):
    x = abs(det(a))
    if x:
        return 3, x
    x = gcd(*(a[3*i+k]*a[3*j+l]-a[3*i+l]*a[3*j+k]
              for i,j in PAIRS for k,l in PAIRS))
    if x:
        return 2, x
    x = gcd(*a)
    return (1, x) if x else (0, 1)

def zero_multiplicity(a):
    if det(a):
        return 0
    if sum(a[3*i+i]*a[3*j+j]-a[3*i+j]*a[3*j+i] for i,j in PAIRS):
        return 1
    return 2 if a[0]+a[4]+a[8] else 3

for d in (2, 3):
    cases = equal = coordinate_cases = coordinate_equal = 0
    for a in product((-d, -1, 0, 1), repeat=9):
        c = tuple(v + (d if i % 4 == 0 else 0) for i,v in enumerate(a))
        rank, torsion = rank_torsion(c)
        residual = sum(v*v for v in a)-d*d*(3-rank)
        assert residual >= 0
        bound = (d+1)**residual * d**zero_multiplicity(a)
        expected = all(v in (-d, 0, 1) if i % 4 == 0 else v == 0 for i,v in enumerate(a))
        assert torsion <= bound and (torsion == bound) == expected, (d,a,torsion,bound)
        # Coordinate kernel iff the nullity is exactly the number of zero columns.
        if sum(all(c[3*i+j] == 0 for i in range(3)) for j in range(3)) == 3-rank:
            rank_a, _ = rank_torsion(a)
            bound_coordinate = (d+1)**residual * d**(3-rank_a)
            assert torsion <= bound_coordinate and (torsion == bound_coordinate) == expected, (d,a,torsion,bound_coordinate)
            coordinate_cases += 1
            coordinate_equal += torsion == bound_coordinate
        equal += torsion == bound
        cases += 1
    assert (cases, equal) == (262144, 27)
    assert coordinate_equal == 27
    print(f'd={d}: {cases} matrices, {equal} exact equality cases; coordinate-kernel checks {coordinate_cases}, equalities {coordinate_equal}; passed')
