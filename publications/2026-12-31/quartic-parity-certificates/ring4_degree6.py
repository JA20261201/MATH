"""Exact unramified mod-four degree-six ring O4."""
from functools import cache
D=6
def coeff(a):return [(a>>(2*i))&3 for i in range(D)]
def pack(a):return sum((x&3)<<(2*i)for i,x in enumerate(a))
def add(a,b):return pack([x+y for x,y in zip(coeff(a),coeff(b))])
def neg(a):return pack([-x for x in coeff(a)])
def sub(a,b):return add(a,neg(b))
@cache
def mul(a,b):
 x,y=coeff(a),coeff(b);z=[0]*(2*D-1)
 for i in range(D):
  for j in range(D):z[i+j]+=x[i]*y[j]
 for i in range(2*D-2,D-1,-1):z[i-D]-=z[i];z[i-D+1]-=z[i]
 return pack(z[:D])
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
def lift(a):return pack([(a>>i)&1 for i in range(D)])
def half(a):
 cs=coeff(a);assert all(x%2==0 for x in cs)
 return sum((x//2)<<i for i,x in enumerate(cs))
@cache
def inv(a):
 assert red(a)
 b=pow(a,62);b=mul(b,sub(2,mul(a,b)));assert mul(a,b)==1;return b
def div(a,b):return mul(a,inv(b))
def dot(a,b):return total(mul(x,y)for x,y in zip(a,b))
def f(a):return total([pow(a,6),a,1])
u=4
sig=sub(pow(u,2),mul(2,lift(half(f(pow(u,2))))))
assert f(sig)==0
def sigma(a):return total(mul(x,pow(sig,i))for i,x in enumerate(coeff(a)))
# actual automorphism order and fixed scalar checks on whole ring
for a in range(4**D):
 z=a
 for i in range(D):z=sigma(z)
 assert z==a
 assert red(sigma(a))==red(mul(a,a))
 if sigma(a)==a:assert a<4
def rootlift(res,k):
 a=lift(res);fx=total([pow(a,k),a,1])
 assert red(fx)==0
 # Newton correction by half the actual mod4 evaluation and derivative inverse.
 derivative=add(mul(k%4,pow(a,k-1)),1)
 return sub(a,mul(2,mul(lift(half(fx)),inv(derivative))))
