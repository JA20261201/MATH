"""Exact field and integer-matrix examples; not the universal theorem proof."""
from itertools import product, combinations
from fractions import Fraction


def rank(a):
    a = [[Fraction(x) for x in row] for row in a]
    r = 0
    for c in range(len(a[0])):
        j = next((j for j in range(r,len(a)) if a[j][c]),None)
        if j is None: continue
        a[j],a[r] = a[r],a[j]
        for i in range(r+1,len(a)):
            if a[i][c]:
                b = a[i][c]/a[r][c]
                for k in range(c,len(a[0])): a[i][k] -= b*a[r][k]
        r += 1
        if r == len(a): break
    return r


def example(p, extension=False):
    # F_9=F_3[i], i^2=-1; prime cases use lambda=2.
    q = p*p if extension else p
    def add(x,y):
        return ((x%p+y%p)%p)+p*((x//p+y//p)%p) if extension else (x+y)%p
    def mul(x,y):
        if not extension: return x*y%p
        a,b = x%p,x//p; c,d = y%p,y//p
        return (a*c-b*d)%p+p*((a*d+b*c)%p)
    lam = p if extension else 2
    C = [(a,b,add(a,b),add(a,mul(lam,b))) for a,b in product(range(q),repeat=2)]
    T = set(C)
    R = {}
    for c in C:
        if c[3] in (0,1):
            R[c] = -1
            swapped = (*c[:3],1-c[3])
            assert swapped not in T
            R[swapped] = 1
    assert len(R)==4*q and sum(v*v for v in R.values())==4*q
    for I in ((0,1),(0,2),(0,3)):
        J = tuple(i for i in range(4) if i not in I)
        left = {tuple(c[i] for i in I): k for k,c in enumerate(C)}
        right = {tuple(c[i] for i in J): k for k,c in enumerate(C)}
        assert len(left)==len(right)==q*q
        M = [[0]*(q*q) for _ in range(q*q)]
        for cell,val in R.items(): M[left[tuple(cell[i] for i in I)]][right[tuple(cell[i] for i in J)]]=val
        # Equality projector: M symmetric, M^2 = -2M, one edge per fractional row.
        for i in range(q*q):
            for j in range(q*q):
                assert M[i][j]==M[j][i]
                assert sum(M[i][k]*M[k][j] for k in range(q*q))==-2*M[i][j]
        X = [[M[i][j]+2*(i==j) for j in range(q*q)] for i in range(q*q)]
        assert rank(X)==q*q-q
    print(f'q={q}: signed residual energy {4*q}, all cuts rank {q*q-q}')

if __name__ == '__main__':
    for p in (3,5,7): example(p)
    example(3,True)
    print('Exact examples passed. The paper proves actual CP upper bounds analytically.')
