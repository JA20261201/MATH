"""Cut incidence replay; no third-party dependencies, no model/rank oracle."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from random import Random

def masks(items, length):
    return (sum(1 << i for i in sub) for sub in combinations(items, length))

def bits(A):
    while A:
        bit = A & -A
        yield bit.bit_length() - 1
        A ^= bit

def verify(k, delta, families):
    n, s, full = 2*k, k-delta, (1 << (2*k))-1
    assert all(A != full for A in families)
    assert all((A & B).bit_count() <= s for A, B in combinations(families, 2))
    live = {}
    for S in masks(range(n), k):
        left  = [i for i, A in enumerate(families) if not (S & ~A)]
        right = [j for j, A in enumerate(families) if not ((full ^ S) & ~A)]
        assert len(left) <= 1 and len(right) <= 1
        if left and right:
            assert left != right
            live[S] = (left[0], right[0])
    reports = 0
    for t in range(delta):
        seen = set()
        for S, (_, v) in live.items():
            mandatory = full ^ families[v]
            assert not (mandatory & ~S)
            for bad in masks(bits(mandatory), t):
                Y = S ^ bad
                assert Y not in seen and S == Y | mandatory
                seen.add(Y)
        W = Fraction(comb((k+delta)//2,t) + comb((k+delta+1)//2,t),2)
        assert W * len(live) <= len(seen) <= comb(n,k-t)
        reports += 1
    return set(live), reports

def planted(k, delta, a, b, add, rng):
    n, s = 2*k, k-delta
    order = list(range(n)); rng.shuffle(order)
    ua = set(order[:k-b]); vb = set(order[k-b:(k-b)+(k-a)])
    free = set(order)-ua-vb
    fam = [sum(1 << i for i in c) for c in (ua|free,vb|free)]
    for _ in range(add):
        w = rng.randint(k,k+s)
        A = sum(1 << i for i in rng.sample(order,w))
        if all((A & B).bit_count() <= s for B in fam):
            fam.append(A)
    return fam

def color(k, delta, modular=False):
    n = 2*k
    p = n-delta if modular else next(z for z in range(n+1,2*n) if all(z % j for j in range(2,isqrt(z)+1)))
    blocks = defaultdict(list)
    U = (1<<delta)-1
    for E in masks(range(delta,n),k-delta):
        key = tuple(sum(pow(i-delta, j, p) for i in bits(E)) % p for j in range(1,delta))
        blocks[key].append(E | U)
    F = max(blocks.values(), key=len)
    full = (1<<n)-1
    H = F+[full ^ S for S in F]
    assert len(H)*p**(delta-1) >= 2*comb(n-delta,k-delta)
    assert len(H) == len(set(H))
    assert all((S^T).bit_count()//2 >= delta for S,T in combinations(H,2))
    return H

if __name__ == '__main__':
    rng=Random(252561)
    cases=reports=lower=0
    # Check every possible endpoint size profile at each small parameter twice:
    # an isolated pair, then a deterministically augmented family.
    for k in range(2,8):
        for delta in range(1,k+1):
            s=k-delta
            for a in range(s+1):
                for b in range(s-a+1):
                    for add in (0,35):
                        fam=planted(k,delta,a,b,add,rng)
                        V,r=verify(k,delta,fam)
                        assert len(V)>=2*comb(a+b,b)
                        if add==0: assert len(V)==2*comb(a+b,b)
                        cases+=1;reports+=r
            if delta>=2:
                H=color(k,delta)
                V,r=verify(k,delta,H); assert V==set(H)
                lower+=1
                if delta==2:
                    H=color(k,delta,True)
                    V,r=verify(k,delta,H); assert V==set(H)
                    ratio=Fraction(len(V),comb(2*k,k))
                    assert Fraction(1,4*k-2)<=ratio<=Fraction(2*k,(k+1)*(k+2))
                    print(f'delta=2 k={k}: constructed {len(H)}/{comb(2*k,k)}; interval OK')
    # Boundary delta=1: all k-subsets yield every possible cut.
    H=list(masks(range(8),4)); assert verify(4,1,H)[0]==set(H)
    print(f'PASS: {cases} planted endpoint-profile cases; {reports} shadow injections; {lower} prime-color constructions and 6 modular delta=2 constructions.')
