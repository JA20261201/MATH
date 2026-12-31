#!/usr/bin/env python3
"""Independent Smith-verification from the eight products. Python 3, SymPy.
No source theorem checker calls. Smith invariants and seven-term pair bases
are recomputed independently of all supplied minor choices; an additional
explicit determinant checks a separately discovered compact-model certificate."""
from itertools import product, combinations
from math import prod,gcd
from sympy import Matrix, ZZ, kronecker_product, zeros
from sympy.matrices.normalforms import smith_normal_decomp, smith_normal_form, hermite_normal_form
F=[
 [[1,0,0,-1,1,0,-1,1],[0,1,0,1,0,1,1,-1],[0,0,1,0,-1,1,1,-1]],
 [[0,0,1,1,0,-1,-1,0],[0,1,-1,-1,-1,-1,0,0],[1,-1,0,1,0,0,-1,-1]],
 [[1,-1,1,1,0,-1,-1,0],[-1,1,1,0,1,0,1,0],[0,0,-1,-1,0,0,-1,-1]],
 [[0,1,0,-1,1,-1,0,-1],[1,-1,0,1,-1,0,1,1],[0,0,-1,0,1,0,-1,-1]]
]
W=[-1,-1,-1,1,-1,1,1,1]
U=[[[0,1,0],[1,0,1],[1,1,0]],[[0,0,1],[0,1,0],[1,0,0]],
   [[0,0,1],[0,1,0],[1,1,1]],[[0,0,1],[0,1,1],[1,1,0]]]
axes=tuple(range(4))
pairs=tuple(combinations(axes,2))
F=list(map(Matrix,F)); U=list(map(Matrix,U))
assert list(map(lambda u:u.det(),U))==[1,-1,-1,-1]
def full(f):
    return {x:sum(w*prod(f[i][x[i],j] for i in axes) for j,w in enumerate(W))
            for x in product(range(3),repeat=4)}
T=full([u*f for u,f in zip(U,F)])
assert set(T.values())=={-1,0,1} and sum(bool(x) for x in T.values())==36
print('Eight products in the compact model: 36 signed units; determinant signs +---.')

def invariants(a):
    d=smith_normal_form(a,domain=ZZ)
    return [abs(int(x)) for x in d.diagonal() if x]

def code(x,subset):
    v=0
    for i in subset:v=3*v+x[i]
    return v

def small_points(radius):
    return [x for x in product(range(-radius,radius+1),repeat=3)
            if gcd(*x)==1 and next(a for a in x if a)>0]

# Reproducible representative of each compact-model annihilator. Computed
# from a Smith transform in this audit; HNF comparison below no longer relies
# on the particular basis a future library build might choose.
frozen=[
 [[0,-1,0,1,0,0,-1,0,1],[0,0,0,0,1,1,0,0,-2]],
 [[0,0,0,0,0,0,1,0,0],[1,0,-1,1,0,1,0,0,0]],
 [[0,0,0,0,0,-1,0,0,1],[0,-1,0,1,-1,0,0,1,0]],
 [[-1,0,1,0,0,0,1,1,0],[-1,1,2,-1,0,0,-1,-1,1]],
 [[1,-1,0,1,-1,0,0,1,1],[0,1,-1,0,1,-2,1,0,2]],
 [[1,0,-1,1,0,0,-1,1,0],[1,-1,1,-1,1,0,0,1,0]]
]
normals={}
for s in pairs:
    c=tuple(i for i in axes if i not in s)
    A=zeros(9,9)
    for x,y in T.items(): A[code(x,s),code(x,c)]=y
    d,h,z=smith_normal_decomp(A,domain=ZZ)
    assert h*A*z==d and abs(h.det())==abs(z.det())==1
    assert list(map(abs,d.diagonal()))==[1]*7+[0]*2
    # Last Smith row transforms form a saturated integral annihilator.
    H=Matrix(frozen[pairs.index(s)]); normals[s]=H
    assert hermite_normal_form(H.T)==hermite_normal_form(h[7:,:].T)
    # A rank-seven factorization turns each 7-minor into a product of two
    # seven-dimensional determinants; find a fresh unit pivot in 2*36 checks.
    left=h.inv()[:,:7];right=z.inv()[:7,:]
    I=next(i for i in combinations(range(9),7) if abs(left.extract(i,range(7)).det())==1)
    J=next(j for j in combinations(range(9),7) if abs(right.extract(range(7),j).det())==1)
    assert abs(A.extract(I,J).det())==1
    assert H*A==zeros(2,9) and invariants(H)==[1,1]
    # Independently regenerate seven products in the 7-plane of this cut.
    kept=[]
    for rad in [1,2,3]:
        points=small_points(rad)
        for v,w in product(points,repeat=2):
            a=Matrix([i*j for i in v for j in w])
            if H*a!=zeros(2,1):continue
            if Matrix.hstack(*(kept+[a])).rank()>len(kept):kept.append(a)
            if len(kept)==7:break
        if len(kept)==7:break
    assert len(kept)==7
    print('pair',''.join('ABCD'[i] for i in s),'Smith 1^7; unit minor',I,J,'det',A.extract(I,J).det(),'; 7 regenerated product directions with factor height',rad)

def stack(free):
    words=tuple(product(range(3),repeat=len(free)))
    ix={x:i for i,x in enumerate(words)};rows=[]
    for pair in combinations(free,2):
        other=[i for i in free if i not in pair]
        for y in product(range(3),repeat=len(other)):
            for n in normals[pair].tolist():
                row=[0]*len(words)
                for a,b in product(range(3),repeat=2):
                    vals=dict(zip(other,y));vals[pair[0]]=a;vals[pair[1]]=b
                    row[ix[tuple(vals[i] for i in free)]]=n[3*a+b]
                rows.append(row)
    return Matrix(rows)

for free in (*combinations(axes,3), axes):
    H=stack(free); expected=18 if len(free)==3 else 80
    # Exact Hermite basis for the row lattice; therefore it has the same SNF
    # invariants as H, without materializing large transformation matrices.
    Hr=hermite_normal_form(H.T)
    assert Hr.cols==expected and invariants(Hr)==[1]*expected
    if len(free)==4: assert H*Matrix(list(T.values()))==zeros(108,1)
    print('slots',''.join('ABCD'[i] for i in free),H.shape,
          'all',expected,'nonzero Smith factors = 1; nullity',H.cols-expected)
# On this explicitly checked compact basis the following ordered 80 rows,
# with column 2 omitted (0-based), were found by independent unit
# elimination. Direct determinant, not an inference from gcd of minors.
I=[30,28,34,42,20,24,48,22,18,85,84,36,4,44,46,29,104,38,10,23,59,40,105,58,11,16,66,17,0,64,1,70,3,35,87,68,2,67,9,7,71,47,12,6,31,54,90,49,33,69,51,37,8,39,94,21,43,78,27,13,72,19,73,75,107,62,106,77,63,60,92,101,25,41,100,53,55,81,45,98]
J=[j for j in range(81) if j!=2]
assert len(set(I))==len(I)==len(J)==80
assert H.extract(I,J).det(method='domain-ge')==-1
print('Compact full-system 80-minor (stored row order, omit column 2): determinant -1.')
print('PASS exact integral proof data. No prime exceptions.')
