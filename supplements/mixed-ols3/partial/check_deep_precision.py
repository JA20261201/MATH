#!/usr/bin/env python3
"""Independent, deterministic necessary-condition check. Python stdlib only.
No model/API/network calls. No rational/CP witness is inferred from Smith survival."""
from itertools import combinations, product
from math import comb
from random import Random

def smith_count(M,p,c):
    """Count Smith invariant factors whose p-valuation is < c.
    This is the minimum generator count of the image over Z/p^c."""
    q=p**c
    A=[[x%q for x in row] for row in M]
    count=0
    while A and c:
        n=len(A)
        cell=next(((i,j) for i,row in enumerate(A) for j,v in enumerate(row)
                    if v%p),None)
        if cell is None:
            A=[[v//p for v in row] for row in A]
            c-=1; q//=p; continue
        i,j=cell; A[0],A[i]=A[i],A[0]
        for row in A: row[0],row[j]=row[j],row[0]
        unit=pow(A[0][0],-1,q); top=A[0][1:]
        A=[[(v-(row[0]*unit%q)*w)%q for v,w in zip(row[1:],top)]
           for row in A[1:]]
        count+=1
    return count

def sets_energy(n,E):
    """Enumerate ALL square integer residuals with sum of squares <= E (E <= 5)."""
    assert E<=5
    z=list(range(n*n))
    for t in range(E+1):
        for cells in combinations(z,t):
            for signs in product((-1,1),repeat=t):
                yield list(zip(cells,signs))
    if E>=4:
        for u in z:
            for v in (-2,2):
                yield [(u,v)]
                if E>=5:
                    for w in z:
                        if w!=u:
                            for s in (-1,1): yield [(u,v),(w,s)]

def base(n,d): return [[d*int(i==k) for k in range(n)] for i in range(n)]
def test(n,j,d,p,a,b):
    assert d%p**a==0 and d%p**(a+1)!=0 and j*(a+b)>n*a
    cases=0
    for cells in sets_energy(n,2*j+1):
        M=base(n,d)
        for pos,x in cells: M[pos//n][pos%n]+=x
        r=smith_count(M,p,a+b)
        # A rank <= n-j rational lift with differences divisible by p^(a+b)
        # must have <=n-j Smith pivots nonvanishing modulo p^(a+b).
        if r<=n-j: raise AssertionError((n,j,d,p,a,b,cells,r))
        cases+=1
    print(f"all n={n}, j={j}, d={d}, p={p}, a={a}, b={b}: {cases:,} passed")
def numeric_ols():
    rng=Random(20261230); n,j=9,3
    for p,a,b in [(2,1,3),(3,1,3),(2,2,5)]:
        for t in (6,7):
            for trial in range(1000):
                cells=rng.sample(range(n*n),t); d=p**a; M=base(n,d)
                for ix in cells: M[ix//n][ix%n]+=rng.choice((-1,1))
                assert smith_count(M,p,a+b)>n-j
    print("n=9, j=3 random sparse matrices: 6,000 passed (not an exhaustive proof)")
def bound_example():
    G=[[2,1,0],[0,2,1],[0,0,2]]; assert smith_count(G,2,3)==2
    G[2][0]=-8; assert det3(G)==0
    print("endpoint n=3,j=1,d=2,Q=4: signed two-path lifts to rank exactly two")
def det3(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def selftest():
    for p in (2,3,5):
        for c in (1,2,3):
            for vals in product((0,1,p,p*p,p**3),repeat=3):
                A=[[v*int(i==j) for j in range(3)] for i,v in enumerate(vals)]
                expected=sum(v%p**c!=0 for v in vals)
                # determinant ±1 operations leave the local count unchanged
                A[2]=[x+5*y for x,y in zip(A[2],A[0])]
                for row in A: row[1]+=2*row[2]
                A[0],A[1]=A[1],A[0]
                assert smith_count(A,p,c)==expected
if __name__=="__main__":
    selftest()
    test(3,1,2,2,1,3); test(3,1,3,3,1,3)
    test(4,2,2,2,1,2)
    numeric_ols(); bound_example()

