"""Exact finite controls for the four-plane and Wronskian examples; no dependencies.
Not a proof of the universal lower bound. Run: python3 check_output_escape.py"""
from fractions import Fraction
from itertools import combinations,product
from math import isqrt

def rank(rows):
    a=[list(map(Fraction,row)) for row in rows]; k=0
    for c in range(len(a[0])):
        i=next((j for j in range(k,len(a)) if a[j][c]),None)
        if i is None:continue
        a[k],a[i]=a[i],a[k]; u=a[k][c]; a[k]=[v/u for v in a[k]]
        for j in range(k+1,len(a)):
            u=a[j][c]; a[j]=[v-u*w for v,w in zip(a[j],a[k])]
        k+=1
        if k==len(a):break
    return k

def forms(t):
    return [((1,0,0,0),(0,1,0,0)),((0,0,1,0),(0,0,0,1)),
            ((-1,0,1,0),(0,-1,0,1)),((0,-t,1,0),(-1,0,0,1))]

def wedge(u,v):
    return [a*y-b*x for a,b in zip(u,v) for x,y in zip(u,v)]

def verify_numeric(t):
    T=[wedge(u,v) for u,v in forms(t)]
    assert rank(T)==4
    assert sum(a*a for row in T for a in row)==16+4*t*t
    b2=0
    for (u,v),w in zip(forms(t),T):
        b2+=sum(a*a for a in v)**2
        for Q in [2,3,4,8,31,256,1048576]:
            for i,j in product(range(4),repeat=2):
                assert (Q*u[i]-v[i])*(Q*u[j]+v[j])==Q*Q*u[i]*u[j]+Q*w[4*i+j]-v[i]*v[j]
    assert b2==10

def planes(p):
    for a,b in combinations(range(4),2):
        piv=(a,b); free=[(i,c) for i in (0,1) for c in range(piv[i]+1,4) if c not in piv]
        for vals in product(range(p),repeat=len(free)):
            x=[[0]*4,[0]*4]; x[0][a]=x[1][b]=1
            for (i,c),v in zip(free,vals):x[i][c]=v
            yield x

def dot(x,y):return sum(v*w for v,w in zip(x,y))
def vanishes(omega,x,y,p):
    u,v=omega
    return (dot(u,x)*dot(v,y)-dot(v,x)*dot(u,y))%p==0

def finite_field_test(p):
    ts=range(p); count=[0]*p;n=0
    for x,y in planes(p):
        n+=1
        if not all(vanishes(w,x,y,p) for w in forms(0)[:3]):continue
        for t in ts:count[t]+=vanishes(forms(t)[3],x,y,p)
    assert n==(p*p+1)*(p*p+p+1)
    for t in ts: assert count[t]==sum(1 for h in range(p) if h*h%p==t)
    print(f"F_{p}: {n} planes, {p} pencils; common transversals = eigenlines for every residue.")

def wronskian(d):
    indices={i+j-1 for i,j in combinations(range(d),2)}
    assert indices==set(range(2*d-3))
    row=[[0]*(2*d-3) for _ in combinations(range(d),2)]
    for r,(i,j) in zip(row,combinations(range(d),2)):r[i+j-1]=j-i
    assert rank(row)==2*d-3

if __name__=="__main__":
    for t in range(1,65):verify_numeric(t)
    print("64 four-output examples, including square controls; all independent with exact ranks/norms for the upper construction.")
    for p in [3,5,7,11]:finite_field_test(p)
    for d in range(3,13):wronskian(d)
    print("Wronskian output rank = 2d-3 for d=3..12; finite controls only.")

