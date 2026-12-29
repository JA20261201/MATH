#!/usr/bin/env python3
"""Symbolic in Q, integer coefficients only: standalone uniform quartic check."""
from itertools import product


def trim(v):
    v=list(v)
    while v and v[-1]==0: v.pop()
    return tuple(v)

def add(u,v):
    w=[0]*max(len(u),len(v))
    for i,a in enumerate(u): w[i]+=a
    for i,b in enumerate(v): w[i]+=b
    return trim(w)

def mul(u,v):
    if not u or not v: return ()
    w=[0]*(len(u)+len(v)-1)
    for i,a in enumerate(u):
        for j,b in enumerate(v): w[i+j]+=a*b
    return trim(w)

def value(p,Q): return sum(a*Q**i for i,a in enumerate(p))
ZERO=(); ONE=(1,); MINUS=(-1,); Q=(0,1); Q2=(0,0,1)
one=(ONE,ZERO,ZERO,ZERO); A=(ZERO,ZERO,ONE,ZERO)
B=(ZERO,ONE,ZERO,ZERO)

def mm(u,v):
    w=[ZERO]*4
    for i,a in enumerate(u):
        for j,b in enumerate(v):
            ea=i//2+j//2; eb=i%2+j%2; c=mul(a,b)
            if ea==2: ea=0; c=mul(c,Q2)
            if eb==2:
                w[2*ea]=add(w[2*ea],mul(c,(-1,0,1)))
                w[2*ea+1]=add(w[2*ea+1],c)
            else: w[2*ea+eb]=add(w[2*ea+eb],c)
    return tuple(w)
U=(A,B,(ZERO,ZERO,MINUS,ONE),(ZERO,ZERO,ZERO,MINUS))
H=((MINUS,ONE,ZERO,ZERO),A,one,(ZERO,MINUS,ZERO,ZERO))
V=tuple((tuple(mul(x,Q) for x in h),one,u) for h,u in zip(H,U))
m=(0,0,0,0); n=(2,0,2,2)
R={43:-1,50:1,52:-1,67:1}; faces=[[],[],[],[]]; rows=[]
for p,z in enumerate(product(range(3),repeat=4)):
    a,b,c,d=z
    t=int(c==(a+b)%3 and d==(a+2*b)%3)
    s=t-int(z in (m,n)); r=R.get(p,0)
    x=one
    for i,j in enumerate(z): x=mm(x,V[i][j])
    x=x[2]
    diff=add(x,trim((-r,-s)))
    assert all(y==0 for y in diff[:2]), (p,z,x,r,s)
    if z.count(0)==1: faces[z.index(0)].append((x+(0,0))[1])
    rows.append((x,s,r,diff[2:]))
assert sum(y[1] for y in rows)==7
assert sum(y[2]*y[2] for y in rows)==4
assert faces==[[0,1,0,0,0,0,1,0], [1,0,0,0,0,0,0,0], [0,0,0,1,1,0,0,0], [0,1,0,0,0,0,1,0]]
print('81 exact symbolic polynomial identities verified; 7 codewords, residual energy 4')
print('face rows:',faces)
for q in (2,3,4,5,6,7,8,9,17,100):
    lifts=[]
    for x,s,r,l in rows:
        L=value(l,q); assert value(x,q)==r+q*s+q*q*L
        lifts.append(abs(L))
    print('Q=%d E=4 max|C|=%d' % (q,max(lifts)))
