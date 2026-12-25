#!/usr/bin/env python3
"""Projection entropy certificate: exact scalar checks and finite matrix controls (stdlib)."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random

DEN = 10 ** 32
def down(x):
    return Q((x * DEN).__floor__(), DEN)
def up(x):
    return -down(-x)
def atanh_log(x):
    assert Q(1) <= x <= 2
    y = (x-1)/(x+1)
    k = 36
    lo = sum((2*y**(2*j+1)/(2*j+1) for j in range(k)), Q(0))
    hi = lo + 2*y**(2*k+1)/((2*k+1)*(1-y*y))
    return down(lo), up(hi)
L2, U2 = atanh_log(Q(2))
def logi(q):
    x = Q(q)
    assert x > 0
    n = 0
    while x < 1:
        x *= 2
        n -= 1
    while x > 2:
        x /= 2
        n += 1
    lo, hi = atanh_log(x)
    return down(lo+n*(L2 if n>=0 else U2)), up(hi+n*(U2 if n>=0 else L2))
# Exact one-log quarter tilt, for all D >=16 by monotonicity.
t, a, c0 = Q(1,4), Q(7,6), Q(27,125)
assert U2 < Q(1123,1620)
assert a*4*U2/15 < c0 < t
k0 = 1+t+c0
y = (k0-a)/(k0+a)
assert y == Q(449,3949)
quarter_min_lo = a-1-2*c0+2*a*(y+y**3/3)
assert quarter_min_lo == Q(153682821647,138561928535250) > Q(11,10000)
assert 1+t-a/16 > 2*c0
# Directed interval arithmetic for D=16, actual theta and the algebraic envelope.
ll, lu = logi(16)
p0, p1 = logi(Q(5,4))
x0, x1 = logi(4)
al0, al1 = down(p0/x1), up(p1/x0)
tl, tu = Q(1,2)-al1, Q(1,2)-al0
gl, gu = ll/15, lu/15
assert 0 < tl-gu <= tu-gl < Q(155,1000)
kl, ku = 1+tl+gl, 1+tu+gu
assert logi(kl)[0]-2*gu > 0 and kl-2*gu-Q(1,16)>0
A, height = Q(81,4), Q(1987,100)
m1 = A-2*gu+A*ll-(A+1)*logi((A+1)/kl)[1]
m2 = A+30*gl+A*ll-(A+1)*logi((A+1)/(kl-2*gu))[1]
assert m1 > Q(200293,10000) and m2 > Q(200398,10000)
assert min(m1,m2)-height > tu-gl and height-A*ll < 0
print("scalar (strict lower bounds): quarter min > 0.0011; tangent branches > 20.0293, 20.0398")
print("envelope height 19.87; offset < 0.155; geometric/algebraic half-price 9.935")

def det(square):
    A = [list(map(Q,row)) for row in square]
    u = Q(1)
    for k in range(len(A)):
        j = next((j for j in range(k,len(A)) if A[j][k]),None)
        if j is None:
            return Q(0)
        if j!=k:
            A[j],A[k] = A[k],A[j]
            u *= -1
        b = A[k][k]
        u *= b
        for j in range(k+1,len(A)):
            t = A[j][k]/b
            for i in range(k+1,len(A)):
                A[j][i] -= t*A[k][i]
    return u

def inertia_at(G,D):
    """Counts above/equal via rational congruences (works at exact eigenvalue D)."""
    H = [[Q(x-D*(i==j)) for j,x in enumerate(row)] for i,row in enumerate(G)]
    pos=0
    while H:
        n=len(H)
        z=next((i for i in range(n) if H[i][i]),None)
        if z is None:
            pair=next(((i,j) for i in range(n) for j in range(i) if H[i][j]),None)
            if pair is None:
                return pos,n
            i,j=pair
            # Congruence replacing basis vector e_i by e_i+e_j.
            H[i]=[H[i][t]+H[j][t] for t in range(n)]
            for t in range(n):
                H[t][i] += H[t][j]
            z=i
        d=H[z][z]
        pos+=int(d>0)
        J=[i for i in range(n) if i!=z]
        H=[[H[i][j]-H[i][z]*H[z][j]/d for j in J] for i in J]
    return pos,0

def run(B,D,minor_audit=True):
    nr=len(B); nc=len(B[0])
    assert all(any(row) for row in B) and all(any(col) for col in zip(*B))
    A=B if nr<=nc else list(zip(*B))
    G=[[sum(u*v for u,v in zip(x,y)) for y in A] for x in A]
    r=inertia_at(G,0)[0]
    above,at=inertia_at(G,D)
    s=above+at
    e=sum(x*x for row in B for x in row)
    diff=6*e-4*r-nr-nc-5*(D-1)*s
    assert diff>=0
    if minor_audit:
        rows=set(); cols=set(); M=0
        for I in combinations(range(nr),r):
            for J in combinations(range(nc),r):
                v=det([[B[i][j] for j in J] for i in I])
                if v:
                    rows.add(I); cols.add(J); M+=v*v
        assert M>=len(rows)*len(cols)>=nr+nc-2*r+1
    return int(s),diff
rng=Random(20261225)
tests=hits=equal=0
for _ in range(250):
    n,m=rng.randint(2,5),rng.randint(2,6)
    B=[[rng.choice([-3,-2,-1,0,0,0,1,2,3]) for _ in range(m)] for _ in range(n)]
    if all(any(r) for r in B) and all(any(c) for c in zip(*B)):
        for D in [16,25]:
            s,v=run(B,D); tests+=1; hits+=bool(s); equal+=int(s>0 and v==0)
for D in [16,17,25,36]:
    for B in ([[1]*D], [[(-1)**i] for i in range(D)]):
        s,v=run(B,D,False)
        assert (s,v)==(1,0); tests+=1; hits+=1; equal+=1
print(f"exact matrix controls: {tests} total, {hits} with a high singular direction, {equal} high equalities")
