"""Exact O/4 for unramified degree4 extension of Q2."""
from functools import cache
def coeff(a):return [(a>>(2*i))&3 for i in range(4)]
def pack(a):return sum((x&3)<<(2*i) for i,x in enumerate(a))
def add(a,b):return pack([x+y for x,y in zip(coeff(a),coeff(b))])
def neg(a):return pack([-x for x in coeff(a)])
def sub(a,b):return add(a,neg(b))
@cache
def mul(a,b):
    x,y=coeff(a),coeff(b);z=[0]*7
    for i in range(4):
        for j in range(4):z[i+j]+=x[i]*y[j]
    for i in range(6,3,-1):
        z[i-4]-=z[i];z[i-3]-=z[i]
    return pack(z[:4])
def prod(xs):
    a=1
    for x in xs:a=mul(a,x)
    return a
def total(xs):
    a=0
    for x in xs:a=add(a,x)
    return a
def pow(a,k):
    b=1
    while k:
        if k&1:b=mul(a,b)
        a=mul(a,a);k>>=1
    return b
def red(a):return sum((x&1)<<i for i,x in enumerate(coeff(a)))
def lift(a):return pack([(a>>i)&1 for i in range(4)])
def half(a):
    cs=coeff(a);assert all(x%2==0 for x in cs)
    return sum((x//2)<<i for i,x in enumerate(cs))
@cache
def inv(a):
    assert red(a)
    b=pow(a,14) # mod2 inverse, not necessarily mod4
    b=mul(b,sub(2,mul(a,b)))
    assert mul(a,b)==1
    return b
def div(a,b):return mul(a,inv(b))
def dot(a,b):return total(mul(x,y) for x,y in zip(a,b))
def matvec(A,v):return [dot(a,v) for a in A]
def matinv(A):
    m=len(A);A=[list(r)+[int(i==j) for j in range(m)] for i,r in enumerate(A)]
    for j in range(m):
        p=next(i for i in range(j,m) if red(A[i][j]));A[j],A[p]=A[p],A[j]
        A[j]=[mul(x,inv(A[j][j])) for x in A[j]]
        for i in range(m):
            if i==j:continue
            c=A[i][j];A[i]=[sub(x,mul(c,y)) for x,y in zip(A[i],A[j])]
    return [r[m:] for r in A]
u=4;u2=mul(u,u)
def f(a):return total([pow(a,4),a,1])
sig=sub(u2,mul(2,lift(half(f(u2)))))
assert f(sig)==0
def sigma(a):return total(mul(x,pow(sig,i)) for i,x in enumerate(coeff(a)))
for a in range(256):
    assert sigma(sigma(sigma(sigma(a))))==a
    assert red(sigma(a))==red(mul(a,a))
    if sigma(a)==a:assert a<4
def orbit(a):
    v=lift(a);ls=[v];z=sigma(v)
    while z!=v:
        ls.append(z);z=sigma(z)
    return ls

