"""Reconstructed independent symbolic 81-cell audit of the universal
two-puncture construction. Integer coefficient dictionaries; no external
files, SAT, or numerical root finding.
"""
from itertools import product
from collections import defaultdict
from fractions import Fraction

# Represent polynomials as (Q exponent, A exponent, B exponent) -> integer.
def clean(p): return {k:v for k,v in p.items() if v}
def add(*args):
    z=defaultdict(int)
    for p in args:
        for k,v in p.items(): z[k]+=v
    return clean(z)
def neg(p): return {k:-v for k,v in p.items()}
def mon(q=0,a=0,b=0,k=1): return {(q,a,b):k} if k else {}
one=mon(); A=mon(a=1); B=mon(b=1); Q=mon(q=1)
def reduce(p):
    # A^2=Q^2, B^2=B−1+Q^2, symbolic integer polynomial.
    out=defaultdict(int)
    stack=[(k,v) for k,v in p.items() if v]
    while stack:
        (q,a,b),v=stack.pop()
        if a>=2: stack.append(((q+2,a-2,b),v))
        elif b>=2:
            stack.extend([((q,a,b-1),v),((q,a,b-2),-v),((q+2,a,b-2),v)])
        else: out[q,a,b]+=v
    return clean(out)
def mul(p,s):
    z=defaultdict(int)
    for (q,a,b),v in p.items():
        for (r,c,d),w in s.items(): z[q+r,a+c,b+d]+=v*w
    return reduce(z)
def prod(ps):
    z=one
    for s in ps: z=mul(z,s)
    return z
def lam(p):
    # projection to coefficient A in basis {1,B,A,AB}
    return clean({q:v for (q,a,b),v in p.items() if (a,b)==(1,0)})
U=[A,B,mul(A,add(B,neg(one))),neg(mul(A,B))]
alpha=[add(B,neg(one)),A,one,neg(B)]
V=[[mul(Q,h),one,u] for h,u in zip(alpha,U)]
grid=list(product(range(3),repeat=4))
n=(2,0,2,2); m=(0,0,0,0)
def T(z):
    a,b,c,d=z
    return int((c,d)==((a+b)%3,(a+2*b)%3))
assert T(n)==T(m)==1
def poly_eval(p,q): return sum(v*q**i for i,v in p.items())
R={}; rows=[]; face=[[] for _ in range(4)]
for i,z in enumerate(grid):
    p=lam(prod(V[k][j] for k,j in enumerate(z)))
    S=T(z)-int(z in (m,n))
    assert p.get(1,0)==S,(z,p,S)
    r=p.get(0,0)
    if r: R[i]=r
    assert not r or all(z)
    if z.count(0)==1: face[z.index(0)].append((z,p.get(1,0)))
    rows.append((i,z,T(z),S,r,p))
assert R=={43:-1,50:1,52:-1,67:1}
assert sum(v*v for v in R.values())==4
print('Symbolic reduction verified all 81 coefficients mod Q².')
print('Centered nonzero integer residual cells:',R)
for k,f in enumerate(face):
    print('zero slot',k,'nonzero target face values',[(z,v) for z,v in f if v])
print('For every Q≥2, A²−Q² and B²−B+1−Q² give four distinct real evaluation pairs; discriminant of B is 4Q²−3>0.')
# Independent rational rank checks on sample evaluations do not prove the
# all-modulus result; the polynomial identities and real factors do.
def rank(M):
    M=[list(map(Fraction,row)) for row in M]; s=0
    for j in range(len(M[0])):
        i=next((i for i in range(s,len(M)) if M[i][j]),None)
        if i is None: continue
        M[i],M[s]=M[s],M[i]; u=M[s][j]
        M[s]=[v/u for v in M[s]]
        for i in range(s+1,len(M)):
            u=M[i][j]
            if u: M[i]=[a-u*b for a,b in zip(M[i],M[s])]
        s+=1
    return s
def cuts(X):
    out=[]
    for k in (1,2,3):
        c,d=[i for i in range(4) if i not in (0,k)]
        M=[[0]*9 for _ in range(9)]
        for z,x in zip(grid,X): M[3*z[0]+z[k]][3*z[c]+z[d]]=x
        out.append(rank(M))
    return out
for q in [2,3,4,5,8,16,31,64]:
    Z=[poly_eval(p,q) for _,_,_,_,_,p in rows]
    X=Z[:]; X[grid.index(n)]+=q
    for i,z,t,s,r,p in rows:
        assert (Z[i]-q*s-r)%(q*q)==0
        assert (X[i]-q*(t-int(z==m))-r)%(q*q)==0
    rf=[(X[i]-q*T(z)+q*q//2)%(q*q)-q*q//2 for i,z in enumerate(grid)]
    assert sum(v*v for v in rf)==q*q+4
    assert cuts(Z)==[4]*3 and cuts(X)==[5]*3
    print(f'Q={q}: E4 double-puncture cuts {cuts(Z)}, E4 single-puncture cuts {cuts(X)}, full E{q*q+4}')
print('PASS')
