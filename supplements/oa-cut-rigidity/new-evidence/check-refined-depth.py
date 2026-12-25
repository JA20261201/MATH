"""Exact arithmetic checks for the refined two-region depth rule.

These finite tests supplement the written entropy argument and the Lean
finite theorem; they are not a proof of an asymptotic statement.
"""
from fractions import Fraction as F
from math import comb

def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0

def gap(h, k, delta, t):
    return delta + F(k, h) - (1+F(1,h))*t + F(h*t*t, (h-1)*(k+t))

def weight(h, k, delta, t):
    return F(choose((k+delta)//2,t)+choose((k+delta+1)//2,t),2)

def optimal_depth(h,k):
    return max(t for t in range(k//3+1)
               if (h-1)*k*k-h*(h-1)*k*t+t*t >= 0)

def visibility_bound(h,k,delta,t,refined=True):
    w=weight(h,k,delta,t)
    D=k+delta
    H=gap(h,k,delta,t) if refined else D-2*t-(1-F(1,h))*(k-t)
    if H<=0 or w<=0: return None
    num=D if refined else D-2*t
    return F(num,H)*F(choose(2*k,k-t),choose(2*k,k))/w

checks=0
for h in range(3,31):
    for k in range(2,120):
        t=optimal_depth(h,k)
        assert gap(h,k,1,t)>=1
        assert t<=k//3
        if t<k//3:
            u=t+1
            assert (h-1)*k*k-h*(h-1)*k*u+u*u<0
        assert gap(h,k,1,k//h)>=1+F(k,h*h*(h*h-1))
        a=visibility_bound(h,k,1,t)
        b=F(2*k*choose(2*k,k-t),choose(2*k,k)*choose(k//2,t))
        assert a is not None and a<=b
        checks+=1
print(f"PASS {checks} exact rational uniform-depth checks.")
for h,d in [(3,4),(4,16),(6,16)]:
    def earliest(refined):
        for k in range(2,100):
            vals=[v for t in range(k+1)
                  if (v:=visibility_bound(h,k,1,t,refined)) is not None]
            if min(vals)<=F(1,d*d): return k
    print(f"h={h}, d={d}: sufficient threshold (old/refined) {earliest(False)}/{earliest(True)}")
h,k,s,t,d=3,12,11,3,3
D0=2*k-s
den=h*(h-1)*(k+t)
g=den*D0+h*h*t*t-((h-1)**2*(k+t)*(k-t)+2*den*t)
cap=den*D0//g
refined=F(cap*choose(2*k,k-t),choose(2*k,k)*weight(h,k,k-s,t))
old=[]
for u in range(k+1):
    D=2*k-s-2*u
    G=h*D-(h-1)*(k-u)
    W=weight(h,k,k-s,u)
    if W>0 and G>0:
        old.append(F((h*D//G)*choose(2*k,k-u),choose(2*k,k)*W))
assert refined==F(48,455) and min(old)==F(11,91)
assert refined<F(1,d*d)<min(old)
print(f"refined grid example: h={h},k={k},s={s},d={d}; refined={refined}, old={min(old)}")
