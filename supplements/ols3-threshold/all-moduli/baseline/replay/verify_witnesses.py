#!/usr/bin/env python3
"""Exact OLS3 upper witnesses. Standard library only. No archive needed.
Order of coordinates: a,b,c,d = 0,1,2. A flat index is 27a+9b+3c+d.
The first column of FIVE is the coefficient for 2X, not X.
"""
from itertools import product
from math import prod
from fractions import Fraction

GRID = tuple(product(range(3), repeat=4))
T = [int(c == (a+b)%3 and d == (a+2*b)%3) for a,b,c,d in GRID]
FIVE = (
 (-1, (1, 2,-1), (1, 2, 1), (0,1,2), ( 2,-1,0)),
 ( 1, (1,-2, 1), (1, 2,-1), (0,1,2), (-2,-1,0)),
 ( 2, (1, 2, 0), (0,-2, 1), (1,0,0), ( 0, 0,1)),
 ( 2, (0, 0, 1), (1, 2, 0), (1,1,2), ( 2, 1,1)),
 ( 2, (1, 0,-1), (1, 2, 0), (1,1,0), ( 2, 0,1)),
)
R = {2:1, 5:1, 20:1, 22:1, 42:-2, 55:1}
B = {6:-1,9:1,15:-2,34:1,38:-1,40:1,43:2,48:-1,51:-2,60:1,69:2,71:1,78:1}

def require(b, msg):
    if not b: raise ArithmeticError(msg)

def rank_over_Q(M):
    A = [[Fraction(y) for y in row] for row in M]
    r = 0
    for j in range(len(A[0])):
        h = next((i for i in range(r,len(A)) if A[i][j]), None)
        if h is None: continue
        A[h],A[r] = A[r],A[h]
        for i in range(r+1,len(A)):
            f = A[i][j]/A[r][j]
            A[i] = [a-f*b for a,b in zip(A[i],A[r])]
        r += 1
    return r

def five():
    require(sum(x*x for x in R.values())==9, "bad residual")
    require(len(FIVE)==5 and len(B)==13 and max(map(abs,B.values()))==2,"bad sizes")
    X = []
    for j,g in enumerate(GRID):
        numerator = sum(w*prod(y[k] for y,k in zip(vec,g)) for w,*vec in FIVE)
        rhs = R.get(j,0) + 2*T[j] + 4*B.get(j,0)
        require(numerator == 2*rhs, (j,g,numerator,rhs))
        X.append(rhs)
    ranks = []
    for i in range(1,4):
        u,v = [h for h in range(1,4) if h!=i]
        A = [[0]*9 for _ in range(9)]
        for y,g in zip(X,GRID): A[3*g[0]+g[i]][3*g[u]+g[v]] = y
        ranks.append(rank_over_Q(A))
    require(ranks == [5,5,5],ranks)
    print("q=1: all 81 integer identities verified, energy 9, support(B) 13, max|B| 2")
    print("exact balanced ranks of this X",ranks)

def polynomial_five():
    """The five-term formula is a polynomial rank-five family with
    linear coefficient T minus the single codeword of index 42.
    Check the numerator at five distinct integers; its degree is <= 4.
    """
    d0 = {2,5,20,22,55}
    d2 = {6:-1,9:1,34:1,38:-1,40:1,48:-1,60:1,71:1,78:1}
    d3 = {15:-1,43:1,51:-1,69:1}
    for t in range(-2,3):
        # Replace the entries +/-2 inside vectors by +/-t. Keep weights.
        f = [(w,tuple(tuple(t if a==2 else -t if a==-2 else a for a in u)
                       for u in factors)) for w,*factors in FIVE]
        for j,g in enumerate(GRID):
            left = sum(w*prod(v[k] for v,k in zip(factors,g)) for w,factors in f)
            right = (j in d0) + t*(T[j]-(j==42)) + t*t*d2.get(j,0) + t**3*d3.get(j,0)
            require(left == 2*right,("polynomial",t,j,left,right))
    print("rank-five polynomial identity verified for all 81 positions")

# Direct polynomial interpolation for the old six-term witness. Each slice
# has degree at most four over Z because s and p are linear in Q.
# The two-cube identity follows by expanding (s+by)^3-(s-by)^3:
# its linear part in b is 2b C(s,s,y) and its cubic part is 2b^3 y^3.
def old(Q,g):
    a,i,j,d = g
    k = (-d)%3
    p,u,r,v,s,y = ((1-Q,-Q,-Q),(1,0,1),(0,1,-Q),(1,1,1),(1,0,Q),(0,1,0))
    def cyc(x,y,z):
        return x[i]*y[j]*z[k] + x[j]*y[k]*z[i] + x[k]*y[i]*z[j]
    F = cyc(p,u,r) + Q*v[i]*v[j]*v[k]
    H = (1+Q)*cyc(s,s,y) + Q**2*y[i]*y[j]*y[k]
    return (F,H-Q*F,Q*(F-H))[a]

def six():
    D = {}
    for j,g in enumerate(GRID):
        c = old(0,g)
        if c: D[j] = c
        # Exact central difference for a polynomial of degree <=4.
        num = old(-2,g)-8*old(-1,g)+8*old(1,g)-old(2,g)
        require(num == 12*T[j],(j,num,T[j]))
    require(D == dict.fromkeys((2,3,8,9,10,21,29,30,36),1),D)
    print("six terms: all 81 constant and linear coefficients verified, energy 9")

if __name__ == "__main__":
    five()
    polynomial_five()
    six()

