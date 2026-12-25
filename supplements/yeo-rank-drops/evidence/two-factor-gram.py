"""Outward exact-rational checks for the two-resultant Gram facet."""
from fractions import Fraction as Q
def ln(x):
    x=Q(x)
    if x<1:
        a,b=ln(1/x); return -b,-a
    def series(y):
        t=(y-1)/(y+1)
        assert 0<=t<=Q(1,3)
        a=2*sum(t**(2*i+1)/(2*i+1) for i in range(32))
        return a,a+2*t**65/(65*(1-t*t))
    k=0
    while x>=2:k+=1;x/=2
    a,b=series(x);c,d=series(Q(2))
    return a+k*c,b+k*d
a,b,c=Q(68,100),Q(6,100),Q(64,100)
def df(x,slope):return 1-(a+slope)/x-b/(x-1)
lo,hi=Q(59269,100000),Q(59270,100000)
assert df(lo,0)<0<df(hi,0)
val=lo-1-a*ln(hi)[1]-b*ln(1-lo)[1]
assert val>Q(22,10000)
x=Q(3,2); assert df(x,c)==0
val2=x-1-(a+c)*ln(x)[1]-b*ln(x-1)[1];assert val2>Q(63,10000)
f16=15-a*ln(16)[1]-b*ln(15)[1];assert f16>Q(1295215,100000)
assert df(Q(16),c)>Q(91,100)
step=5*f16+(16*a+4*c)*ln(2)[0]
assert step>Q(74076,1000)
print('f minus log slope on lower/upper pieces > .0022, .0063')
print('f(16)>12.95215; cross slope >.91; s5 last triple requires w>74.076 when alpha>=2')
