from fractions import Fraction as F
from math import factorial
S=10**6
for m in range(1,16):
    lo,hi=S,16*S+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**m<=16*S**m: lo=mid
        else: hi=mid
    a=F(lo,S)
    assert a**m<=16 < F(lo+1,S)**m
    x=m*a
    if x>=15:
        print(m,'infeasible')
        continue
    assert m<=11
    for n,cap in [(16,1),(15,4)]:
        t=n-m
        assert t>0 and 256*((15-x)/t)**t<cap
    print(m,'both norm inequalities pass')
for r in range(2,18):
    assert 16*(r-2)**r < 2*r**r
for r in range(7,18):
    assert 64*(r-6)**(r-2)<4*(r-2)**(r-2)
print('terminal peeling finite scalar checks pass')
