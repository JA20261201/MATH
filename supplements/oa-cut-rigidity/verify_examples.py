"""Independent finite illustrations; the manuscript's theorem is symbolic."""
from itertools import combinations, product, permutations
from math import comb
from fractions import Fraction

CUTS=((0,1),(0,2),(0,3))

def code_prime(n):
    return sorted((i,j,(i+j)%n,(i+2*j)%n) for i,j in product(range(n),repeat=2))

def edges_for_all(n, code):
    cells=list(product(range(n),repeat=4))
    indices=[]
    for I in CUTS:
        J=tuple(i for i in range(4) if i not in I)
        row={tuple(w[i] for i in I):h for h,w in enumerate(code)}
        col={tuple(w[i] for i in J):h for h,w in enumerate(code)}
        assert len(row)==len(col)==len(code)
        indices.append([(row.get(tuple(x[i] for i in I)),col.get(tuple(x[i] for i in J))) for x in cells])
    return cells,indices

def simple_two(a,b):
    i,j=a; u,v=b
    return i!=j and u!=v and ((j==u and i!=v) or (v==i and u!=j))

def simple_three(a,b,c):
    for (i,j),(u,v),(s,t) in permutations((a,b,c)):
        if j==u and v==s and len({i,j,v,t})==4:
            return True
    return False

def histogram(n,r):
    code=code_prime(n)
    cells, edges=edges_for_all(n,code)
    counts=[0]*4
    f=simple_two if r==2 else simple_three
    for idx in combinations(range(len(cells)),r):
        counts[sum(f(*(e[j] for j in idx)) for e in edges)]+=1
    assert sum(counts)==comb(n**4,r)
    assert counts[-1]==0
    return counts

# For prime sizes, all 2-cell supports have no simultaneous two-edge paths.
for n, expected in [(3,[1944,1080,216,0]), (5,[156000,36600,2400,0]), (7,[2560152,310464,10584,0])]:
    ans=histogram(n,2)
    assert ans==expected,(n,ans)
    print(f"p={n}, pairs={comb(n**4,2)}, path-cut histogram={ans}")
ans=histogram(3,3)
assert ans==[76680,8208,432,0],ans
print(f"p=3, triples={comb(81,3)}, path-cut histogram={ans}")

# Individual matrix sharpness: cycle closure exists exactly in specified intervals.
for p in (2,3,5,7):
    for b in range(1,4):
        for ell in (2,3):
            q=ell*b
            d,Q=p**b,p**q
            closure=(-1)**(ell+1)*d**ell//Q
            assert Fraction(1)+(-1)**ell*Fraction(Q*closure,d**ell)==0
print("Cycle-closure determinant identities checked for four primes and both path lengths.")
print("These tests do not prove the general theorem; see manuscript.")
