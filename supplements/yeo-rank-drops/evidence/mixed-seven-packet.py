"""Exact rational scalar checks for the narrow mixed g=5 strong-core packet."""
from fractions import Fraction as Q
def ln0(x):
    t=(x-1)/(x+1);assert 0<=t<=Q(1,3)
    y=2*sum(t**(2*k+1)/(2*k+1) for k in range(28))
    return y,y+2*t**57/(57*(1-t*t))
def ln(x):
    x=Q(x)
    if x<1:
        a,b=ln(1/x);return -b,-a
    k=0
    while x>=2:x/=2;k+=1
    a,b=ln0(x);c,d=ln0(Q(2));return a+k*c,b+k*d
F16=Q(1314596943,10**8); a=Q(562,1000); c=Q(73,100); b=Q(69020,10**6); d=Q(31720,10**6)
S=70-5*F16-a*ln(49)[0]-4*c*ln(2)[0]
assert S<Q(6,100)
assert 70-5*F16-4*c*ln(2)[0]<a*ln(55)[0]
# f(2)-c ln 2, f(1)=0 patch does not concern x>=2
D2=1-(a+c)*ln(2)[1]-d*ln(3)[1]
assert D2>Q(6,100)
assert 1-(a+c)/2-b-d*Q(2,3)>0
k=Q(912602,10**6);u=Q(26,100);y=Q(143,100)
assert Q(6,100)<k*u*u
assert 2*(1+u*u/14)<y*y
assert 16+Q(6,100)/k<21
assert 3*(7-u*u-y*y-3*y)>(5*u/2)**2
print('G<55; remaining Gram surplus<.06; μ6<2; U<.26 and Y<1.43; μ1<21; joint norm-angle<7')
