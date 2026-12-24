"""Independent finite diagnostics for torsion transfer, using exact Smith forms."""
import random
from itertools import product
from math import prod
from sympy import Matrix, eye, ZZ
from sympy.matrices.normalforms import smith_normal_form

def smith(M):
    S=smith_normal_form(M, domain=ZZ)
    return [abs(int(S[i,i])) for i in range(min(S.shape))]
def check(A,d):
    n=A.rows
    C=d*eye(n)+A
    sc=smith(C)
    s=sc.count(0)
    finite=[x for x in sc if x]
    count=0
    for j in (1,2,3):
        sj=smith(C*A**j)
        order=prod(x for x in sj if x)
        # This is the stronger exact torsion transfer cardinal comparison.
        from math import gcd
        d_times=prod(x//gcd(x,d**j) for x in finite)
        assert d_times<=order and order%d_times==0
        for q in (1,2,4,9,17,20,40,42):
            N=d*2**q
            if N<d**j: continue
            h=s+sum(x%N==0 for x in finite)
            assert (N//d**j)**(h-s)<=order
            count+=1
    return count,s>0
total=sing=checks=0
# Exhaust all 2x2 errors with entries [-4,4], d=4.
for v in product(range(-4,5),repeat=4):
    c,z=check(Matrix(2,2,v),4)
    checks+=c;total+=1;sing+=z
rng=random.Random(1807)
# Force singular blocks with varied remaining columns, and non-normal upper triangular couplings.
for d in (4,8):
    for n in (3,4,5,6):
        for repeat in range(60):
            A=Matrix(n,n,lambda i,j:rng.randrange(-2,3))
            if repeat%3==0:
                for i in range(n):A[i,0]=-d if i==0 else 0
            elif repeat%3==1:
                for i in range(n):A[i,0]=-d*(i==0)+int(A[i,1])+d*(i==1)
            c,z=check(A,d);checks+=c;total+=1;sing+=z
print('integer matrices:',total,'singular C:',sing,'torsion lower-bound cases:',checks)
