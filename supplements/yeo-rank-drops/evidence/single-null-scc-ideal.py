"""Exact scalar and finite-example replay for the ideal single-null-SCC theorem.
Python standard library only. Examples validate bookkeeping, not the universal claim.
"""
from fractions import Fraction as F
from itertools import product

# Bounds on natural logarithms via 2 atanh(s). Next-term geometric tail.
def log01(x):
    assert 1 <= x <= 2
    t=(x-1)/(x+1)
    N=20
    lo=2*sum(t**(2*i+1)/(2*i+1) for i in range(N))
    return lo,lo+2*t**(2*N+1)/((2*N+1)*(1-t*t))
L2,U2=log01(F(2))
def logi(x):
    k=x.bit_length()-1
    l,u=log01(F(x,2**k))
    return k*L2+l,k*U2+u
weights=[(4591,16),(247,15),(874,31),(113,47),(113,1201)]
# 5*16**2-5*16+1=1201, not its crude upper bound.
assert weights[-1][1]==5*16**2-5*16+1
F16=15-sum(F(w,10000)*logi(n)[1] for w,n in weights)
assert F16>F(1323645,100000)
assert F16+F(4591,10000)*4*L2>F(29,2)
assert F(74,1000)*32<=4*F(116,100)*L2
assert 5**6<4**7                        # alpha<1/6
assert 64*224**14>295**14               # exact endpoint of trace exclusion
assert 2*(4*L2)**2>15                  # exponential >e>2>16/9
assert F(5,6)*28+F(8,6)>16             # defective case: worst alpha=1/6
assert 17-F(17-8,6)==F(31,2)           # strict since alpha<1/6
print('scalar: 5-factor hinge + retained determinant >14.5; q32 angular, cofactor, trace, entropy: PASS')
# Monotone support bound: if z>=3 then P>=16; for z<=2 check corner
# values H=1,2 (all H>=2 bounded by H=2).
assert [(z,H) for z in range(3) for H in [1,2] if (z+1)**2*16**max(0,H+1-z)<16]==[(2,1)]
print('P<16 with nonzero capped mass forces only z=2 and one finite contributor: PASS')

def add4(A):
    return [[a+4*(i==j) for j,a in enumerate(row)] for i,row in enumerate(A)]
def mm(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return [list(x) for x in zip(*A)]
def E(A):return sum(v*v for row in A for v in row)
def ranks_Q(A):
    A=[list(map(F,r)) for r in A];k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        A[k],A[i]=A[i],A[k]
        for i in range(k+1,len(A)):
            c=A[i][j]/A[k][j]
            A[i]=[x-c*y for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A):break
    return k
def join(A,B,U):
    return [list(a)+list(u) for a,u in zip(A,U)]+[[0]*len(A)+list(b) for b in B]
def modsmith(A,t=34):
    M=2**t;B=[[e%M for e in row] for row in A];out=[]
    while B:
        n=len(B)
        vals=[((x & -x).bit_length()-1,i,j) for i,r in enumerate(B) for j,x in enumerate(r) if x]
        if not vals:out += [t]*n;break
        v,i,j=min(vals); out.append(v); B[0],B[i]=B[i],B[0]
        for row in B:row[0],row[j]=row[j],row[0]
        inv=pow(B[0][0]>>v,-1,M)
        B=[[(B[i][j]-(B[i][0]>>v)*inv*B[0][j])%M for j in range(1,n)] for i in range(1,n)]
    return out
def mass(A):
    return sum(max(v-2,0) for v in modsmith(add4(A)))
# Check modular eliminator against exhaustive kernel sizes at every low modulus.
sets=0
for entries in product((-2,0,2),repeat=4):
    B=[entries[:2],entries[2:]];vals=modsmith(B,4)
    for t in range(1,5):
        m=2**t
        k=sum(all(sum(a*x for a,x in zip(row,u))%m==0 for row in B) for u in product(range(m),repeat=2))
        assert k==2**sum(min(v,t) for v in vals);sets+=1
print('independent modular-Smith/kernel comparisons:', sets)

# Unimodular conjugate of (-4) direct sum a two-step nilpotent Jordan block.
B=[[-3,-4,-1],[-1,0,1],[-3,-4,-1]]
U=[[1,-1,0],[0,1,0],[1,-1,1]]
base=[[-4,0,0],[0,0,1],[0,0,0]]
assert mm(B,U)==mm(U,base)
assert all(B[i][j] for i in range(3) for j in range(3) if i!=j)
V=[row[1:] for row in U]
assert ranks_Q([x+y for x,y in zip(V,mm(mm(tr(B),B),V))])==3
assert modsmith(add4(B))==[0,4,34] and ranks_Q(add4(B))==2
# C has one nilpotent Jordan block of order 2: geometric nullity 1, algebraic 2.
D=[[-3,1],[-1,-5]]
assert mm(add4(D),add4(D))==[[0,0],[0,0]] and ranks_Q(add4(D))==1
assert mass(B)==34 and mass(D)==32
# q=32 endpoint is genuine: nonsingular signed path of length 16 attains E=16
# and one high factor. Couple it to the two singular strong blocks as well.
path=[[int(j==i+1) for j in range(17)] for i in range(17)]
assert modsmith(add4(path))==[0]*16+[34] and mass(path)==2*E(path)
cases=0;transfers=0;lowg=0
for entries in product((-1,0,1),repeat=6):
    T=[list(entries[k:k+2]) for k in (0,2,4)]
    A=join(B,D,T)
    v=mass(A);assert v<=mass(B)+mass(D)+2*E(T) and v<=2*E(A)
    if v!=mass(B)+mass(D):transfers+=1
    if ranks_Q(add4(A))==4:lowg+=1
    cases+=1
Ucross=[[int(j==16 and i==0) for j in range(17)] for i in range(5)]
coupled=join(A,path,Ucross)
assert mass(coupled)<=2*E(coupled)
print('triangular couplings:',cases,'nonadditive masses:',transfers,'global nullity one:',lowg)
print('non-Gram-invariant zero primary; defective -4; coupled length-16 endpoint path: PASS')
