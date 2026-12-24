"""Independent exact integer checks; not used as assumptions in proof."""
from itertools import product, combinations
from random import Random
from sympy import Matrix, eye, zeros, ZZ
from sympy.matrices.normalforms import smith_normal_form
from collections import Counter
rng = Random(20261224)
counts = Counter()
examples = []

def paths_shape(A, h, t):
    n=A.rows
    out,inc={},{}
    for i,j in product(range(n),repeat=2):
        a=A[i,j]
        if a:
            if a not in (-1,1) or i==j or i in out or j in inc:
                return False
            out[i]=j;inc[j]=i
    lengths=[];used=set()
    for i in out:
        if i not in inc:
            v=i; l=0
            while v in out:
                if v in used:return False
                used.add(v);v=out[v];l+=1
            lengths.append(l)
    return len(used)==len(out) and lengths==[t]*h

def check(A,b,tag):
    d=2**b;n=A.rows;C=d*eye(n)+A
    D=smith_normal_form(C,domain=ZZ)
    s=[abs(int(D[i,i])) for i in range(n)]
    m=sum(int(a)**2 for a in A)
    singular=0 in s
    counts['matrices']+=1;counts[tag]+=1;counts['singular']+=singular
    qvalues=sorted(set(range(1, min(3*b*d+2,45)))|{b*(2*d),b*(2*d)+1,65,97})
    for q in qvalues:
        N=2**(b+q);t=(q+b-1)//b;h=sum(a%N==0 for a in s)
        counts['q_checks']+=1
        if h:
            counts['positive_deficit']+=1
            counts['singular_positive_deficit']+=singular
            counts['deficit_at_least_3']+=h>=3
            counts['singular_deficit_at_least_3']+=singular and h>=3
        assert m>=h*min(t,2*d),('BOUND_FAIL',b,q,A,D,h,m)
        if h and m==h*t and t<=2*d and t<d*d:
            counts["equality_t_le_2d_below_d2"]+=1
            counts["equality_boundary_t_eq_2d"]+=t==2*d
            assert not singular and paths_shape(A,h,t),('CLASS_FAIL',b,q,A,D,h,m)
        if singular:
            I=[sum(int(A[i,j])**2 for j in range(n)) + sum(int(A[j,i])**2 for j in range(n) if j!=i) for i in range(n)]
            assert max(I)>=2*d-1,('INCIDENT_FAIL',A,D,I)
            if max(I)<=2*d-1 and h:
                assert m>=h*min(t,2*d),('REGULAR_FAIL',A,D,I)
                counts['low_incident_singular_checks']+=1
                if t>=2*d-1:
                    counts['low_incident_high_precision_checks']+=1
    return m,s

for vals in product(range(-2,3),repeat=4):
    A=Matrix(2,2,vals)
    for b in (1,2):check(A,b,'exhaust_2x2')
for vals in product((-1,0,1),repeat=9):
    check(Matrix(3,3,vals),1,'exhaust_3x3_ternary')
# Focused energy-capped sparse 4x4, including all support choices and signs through 3 terms.
for k in range(4):
    for cells in combinations(range(16),k):
        for signs in product((-1,1),repeat=k):
            arr=[0]*16
            for i,a in zip(cells,signs):arr[i]=a
            check(Matrix(4,4,arr),1,'exhaust_4x4_energy_le3')
# Random integer matrices, including intentional singular corrections and low-energy paths.
for _ in range(2200):
    n=rng.randrange(2,11);b=rng.choice((1,2,3));d=2**b
    A=zeros(n)
    for i in range(rng.randrange(0,3*n+1)):
        u,v=rng.randrange(n),rng.randrange(n)
        A[u,v]=rng.choice((-2,-1,1,2))
    if rng.randrange(2)==0:
        # Force C to have constant null vector, without assuming diagonal energy.
        for i in range(n):A[i,i]=-d-sum(A[i,j] for j in range(n) if j!=i)
    if rng.randrange(3)==0:
        # Several exact zero rows of C and a dense off-diagonal elsewhere.
        for i in range(rng.randrange(1,n+1)):
            for j in range(n):A[i,j]=-d if i==j else 0
    check(A,b,'random')
# Singular equality structures at minimum incident energy, directed regular circulants.
for b in (1,2,3):
    d=2**b
    for n in range(d,d+13):
        for _ in range(7):
            shifts=[1]+rng.sample(range(2,n),d-2)
            A=-eye(n)
            for i in range(n):
                for s in shifts:A[i,(i+s)%n]=-1
            sign=Matrix.diag(*[rng.choice((-1,1)) for _ in range(n)])
            A=sign*A*sign
            m,s=check(A,b,'regular_signed')
            assert m==d*n and s.count(0)==1
            assert all(sum(int(A[i,j])**2 for j in range(n))+sum(int(A[j,i])**2 for j in range(n) if j!=i)==2*d-1 for i in range(n))
# Path and deletion attainment witnesses, using actual rational rank of the original lifts.
for b in (1,2,3):
    d=2**b
    for t in range(1, min(2*d,16)+1):
        for k in (1,2,3):
            n=k*(t+1)+rng.randrange(0,3)
            A=zeros(n);C=d*eye(n);X=C.copy()
            for block in range(k):
                i=block*(t+1)
                for j in range(i,i+t):A[j,j+1]=X[j,j+1]=-1
                X[i+t,i]=-d**(t+1)
            for q in (b*(t-1)+1,b*t):
                Q=2**q
                assert all(int(a)%(d*Q)==0 for a in X-(d*eye(n)+A))
                assert X.rank()==n-k and sum(int(a)**2 for a in A)==k*t
                counts['actual_path_lift_rank_tests']+=1
            check(A,b,'path_witness')
for n in range(1,13):
    for k in range(1,n+1):
        A=Matrix.diag(*([-2]*k+[0]*(n-k)))
        assert (2*eye(n)+A).rank()==n-k
        check(A,1,'deletion_witness')
        counts['actual_deletion_rank_tests']+=1
print('All exact integral Smith-normal-form tests passed.')
for key in sorted(counts):print(f'{key}={counts[key]}')
