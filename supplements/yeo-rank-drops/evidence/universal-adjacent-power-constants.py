from fractions import Fraction as F
def log_bounds(t):
    # log((t+1)/(t-1)), t>1
    lo=2*sum(F(1,(2*k+1)*t**(2*k+1)) for k in range(5))
    hi=lo+F(2,11*t**9*(t*t-1))
    return lo,hi
l2,u2=log_bounds(3)
for d,b,a,z in [(4,2,F(3,2),F(151,100)),
                (8,3,F(2),F(215,100)),
                (16,4,F(28,10),F(281,100))]:
    lo,hi=log_bounds(2*d+1)
    c=F(1,2*(d+1))
    assert a<b*l2+lo-c and b*u2+hi-c<z
assert F(6,17)-F(3,10)>F(1,20)>F(1,100)
assert F(3,2)*(F(2,3)-F(1,2))>F(15,100)
assert 2*(F(4,3)-1)>F(31,100)
# Exact ceilings in the two illustrative examples using rational log bounds.
for d,b,lo_target,hi_target in [(32,5,45,46),(64,6,91,92)]:
    t=2*d+1
    l2,u2=F(6931,10000),F(694,1000)
    assert d*d*F(2,t)>lo_target*u2
    assert d*d*F(2*t,t*t-1)<hi_target*l2
    print("example d=",d,"extra ceiling=",hi_target)
for b in (2,3,4):
    assert F(7,5)*b*b-2*b<=2**b
assert F(7,5)*16-24*F(1,5)*4+F(3,5)>0 # positive quadratic recurrence at b=4
print("All exact rational comparisons PASS.")
