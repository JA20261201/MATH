"""Rational certificates for the explicit parameter examples (not a formalization of the matrix proof)."""
from fractions import Fraction as F
from math import factorial

def log_interval(x, n=30):
    z=(F(x)-1)/(F(x)+1)
    assert 0 <= z < 1
    lo=2*sum(z**(2*i+1)/F(2*i+1) for i in range(n))
    hi=lo+2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
    return lo,hi

l2,u2=log_interval(2)
l5,u5=log_interval(5)
assert l2>F(6931,10000)
assert u5<F(160944,100000)
# B_4,2=1/10+5*exp(-11/10), exp(11/10)>3 using positive terms.
assert sum(F(11,10)**i/factorial(i) for i in range(6))>3
B2=F(177,100)
assert F(1,10)+F(5,3)<B2
# B_4,3=1/10+(3/2)exp((2/3)(ln5-.1)-1).
x=F(2,3)*(u5-F(1,10))-1
assert 0<x<1
B3=F(1006,625)
assert F(1,10)+F(3,2)/(1-x)<B3
for q in range(17,21):
    t=(q+1)//2
    assert 16+2*(q-2)*F(6931,10000)/B2>3*t-1
    print('d=4, k=3, q=',q,': lower',3*t)
assert 36*F(6931,10000)/B3>F(31,2)
assert 38*F(6931,10000)/B3>16
print('d=4: k=3 plateau q>=40; all-k plateau q>=42')
assert 9**17<8**18
assert 3*u2<F(21,10)
assert F(16,17)*(64-1-2*F(21,10))/2>27
print('d=8 all-k path lower at t<=28')
assert 5**6<4**7 and 15-4*u2>12
for q in (21,24):
    t=(q+1)//2
    cap=3*t-1
    assert 32+(q-2)*F(6931,10000)/B2>cap
    assert F(cap-(q+2),1)/F(5,6)<11
    assert (cap-13)+F(10,6)<q
    print('d=4, k=3, q=',q,': lower',3*t)
assert F(16,17)*60/2>28
print('d=8: wider all-k path lower at t<=29')
for q in (21,23,26):
    t=(q+1)//2
    cap=3*t-1
    assert 32+(q-2)*F(6931,10000)/B2>cap
    p_bound=F(cap-(q+2),1)/F(5,6)
    p_int=(p_bound.numerator-1)//p_bound.denominator
    assert (cap-14)+F(p_int,6)<q
    print('strengthened rank bound: d=4, k=3, q=',q,': lower',3*t)
