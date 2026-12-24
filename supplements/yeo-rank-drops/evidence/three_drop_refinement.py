"""Exact integer and rational filters, not enumeration of the original matrices."""
from fractions import Fraction as F
from math import factorial
# rigorous exp(1) upper: Taylor partial sum plus geometric bound on remainder
P=sum(F(1,factorial(i)) for i in range(8))
tail=F(1,factorial(8))/(1-F(1,9))
assert P>F(8,3) and P+tail<F(2719,1000)
assert 16/F(8,3)==6 and 16*F(2719,1000)<44 and 16*F(2719,1000)**2<119
bounds={14:5,15:16,16:43,17:118}
expected={27:1,28:0,29:7,30:1,31:21,32:7,33:1,34:0}
for q in range(27,35):
    L=min(16,(q+1)//2); out=[]
    for e in range(16,3*L):
        for p in range(5,e+1):
            for w in range(14,e):
                u=e-w; m=e+1-p
                if u>m or 6*(q+2)+6*p+4>=6*e+p or 6*q+6*w+4>=6*e+p: continue
                assert w<=17
                B=[(W,z) for W in range(14,w+1) for z in range(e+1)
                   if W+1<=p+z and (z+1)**2<=bounds[W]]
                if B: out.append((e,p,w,B))
    assert len(out)==expected[q]
    if len(out)==1: assert out[0]==(q+14,13,15,[(15,3)])
    print(q,len(out),*out[:1] if len(out)==1 else [])
assert F(8,5)*9+F(1,100)*18 <23*F(6931,10000)
assert F(8,5)*15+F(1,100)*18 <35*F(6931,10000)
print('nullity-two q27/28 and q>=39 scalar inequalities pass')
assert 21**15<64*16**15
# Rational coefficients for the Gram g estimates.  0.6931 < ln2 < 0.6932.
z=F(1,3); n=10
lo=2*sum(z**(2*i+1)/F(2*i+1) for i in range(n))
hi=lo+2*z**(2*n+1)/(F(2*n+1)*(1-z*z))
assert F(6931,10000)<lo<hi<F(6932,10000)
amin=F(1,4)/hi+F(1,4); amax=F(1,4)/lo+F(1,4)
cmin=amin-F(1,2); cmax=amax-F(1,2)
assert cmin>F(11,100) and cmin*F(2,31)>F(7,1000)
assert F(1,2)+lo/2>F(8465,10000)
assert 1-amax/16-cmax/15>F(95,100)
assert 1-amax-cmax>F(278,1000)
assert F(11,100)+F(278,1000)/7>F(1465,10000)
# ln7 >= ln4 > 1.3862 suffices for small y branch: 0.11*ln7>.1465.
assert F(11,100)*2*lo>F(1465,10000)
assert F(1465,10000)/F(95,100)<F(16,100)
assert F(1395,10000)/F(95,100)<F(15,100)
assert F(1516,100)*(F(116,100)/3)**3<1
assert F(1515,100)**2*(F(315,100)/7)**7<1
for m in (4,5):
    assert F(16075,1000)**2*(1-F(3,m))**m<4
print('q>=37 plateau certificate constants pass')
# Exact rational upper bounds for the m-th root determinant filter.
scale=10**6
for m in range(1,16):
    lo,hi=scale,16*scale+1
    target=16*scale**m
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**m<=target: lo=mid
        else: hi=mid
    y=F(lo,scale)
    assert y**m<=16<F(lo+1,scale)**m
    numerator=15-m*y
    if numerator<=0:
        print('m=',m,'impossible by top energy')
    else:
        upper=4096*(numerator/(17-m))**(17-m)
        assert upper<2
        print('m=',m,'exact determinant upper < 2')
print('q>=35 plateau certificate constants pass')
