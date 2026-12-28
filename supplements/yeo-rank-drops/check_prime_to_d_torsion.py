"""Exact supporting tests of the torsion inequality and equality structure."""
from itertools import combinations, product
from math import gcd
from random import Random


def det(a):
    n = len(a)
    if n == 0:
        return 1
    return sum((-1)**j * a[0][j] * det([row[:j] + row[j+1:] for row in a[1:]])
               for j in range(n))


def rank_and_torsion(a):
    n = len(a)
    for r in range(n, 0, -1):
        g = 0
        for I in combinations(range(n), r):
            for J in combinations(range(n), r):
                g = gcd(g, abs(det([[a[i][j] for j in J] for i in I])))
        if g:
            return r, g
    return 0, 1


def prime_to_d(t, d):
    while (g := gcd(t, d)) > 1:
        t //= g
    return t


def equality_structure(a, d):
    n = len(a)
    I = [i for i in range(n) if a[i][i] == 1 and all(a[i][j] == a[j][i] == 0 for j in range(n) if i != j)]
    J = [i for i in range(n) if i not in I]
    # Remaining block = -dP iff symmetric and M^2=-dM.
    return all(a[i][j] == a[j][i] and sum(a[i][k]*a[k][j] for k in J) == -d*a[i][j]
               for i in J for j in J)


def test(a, d):
    n = len(a)
    c = [[a[i][j] + (d if i == j else 0) for j in range(n)] for i in range(n)]
    rank, tor = rank_and_torsion(c)
    R = sum(x*x for row in a for x in row) - d*d*(n-rank)
    assert R >= 0
    T = prime_to_d(tor, d)
    assert T <= (d+1)**R, (a,d,T,R)
    assert (T == (d+1)**R) == equality_structure(a,d), (a,d,T,R)
    return int(T == (d+1)**R)


def main():
    total = equal = 0
    for d in (2,3,4,5):
        for xs in product(range(-d,d+1), repeat=4):
            equal += test([list(xs[:2]),list(xs[2:])], d)
            total += 1
    rng = Random(20261228)
    for d in (2,3,4,5,8):
        for _ in range(300):
            a = [[rng.randint(-d,d) for j in range(3)] for i in range(3)]
            equal += test(a,d)
            total += 1
    # Noncoordinate orthogonal projection P on the remaining block.
    for d in (2,4,8):
        a = [[1,0,0],[0,-d//2,-d//2],[0,-d//2,-d//2]]
        assert test(a,d)==1
        total += 1; equal += 1
    print(f'{total} exact cases; {equal} equality cases. Universal result is a written proof.')


if __name__ == '__main__':
    main()
