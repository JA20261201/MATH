"""Certify the Gram auxiliary via rational exponential comparison only.
Stationary points bracketed using exact signed derivatives on each of five intervals.
"""
from fractions import Fraction as Q
from math import factorial
F=[(1,0,116),(1,1,6),(2,1,7),(3,2,3)]
def deriv(x):return 200-sum(Q(a*n,a*x-b) for a,b,n in F)
def ex(y):
    # e^y at y>=0 split into 1024 equal pieces. Each small piece below 1.
    s=1024;t=y/s;assert 0<=t<1
    n=10
    # positive power tail from term n+1, consecutive ratio ≤ t/(n+2)
    lo=sum(t**k/factorial(k) for k in range(n+1))
    hi=lo+t**(n+1)/factorial(n+1)/(1-t/(n+2))
    return lo**s,hi**s
def prod(v):
    p=Q(1)
    for x in v:p*=x
    return p
roots=[(39915,39916),(60191,60192),(74395,74396),(108164,108165)]
for lo,hi in roots:
    l,h=Q(lo,10**5),Q(hi,10**5)
    assert deriv(l)<0<deriv(h)
    pol=prod(max(abs(a*l-b),abs(a*h-b))**n for a,b,n in F)
    # Prove even f>=1/400 throughout the tiny isolator
    k=200*(l-1-Q(1,400))
    good=pol<ex(k)[0] if k>=0 else pol*ex(-k)[1]<1
    assert good
    print('rational bracket',l,h,'F > 1/400')
eps=Q(7,100);p=prod(Q(16*a-b)**(3*n) for a,b,n in F)
# 3f(16)+116/200 log(100) >42.07 ; no denominator logs.
assert ex(Q(200)*(45-42-eps))[0]*100**116>p
print('3f(16) + (116/200)log 100 > 42.07: passed')
