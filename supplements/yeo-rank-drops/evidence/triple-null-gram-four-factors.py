"""Rigorous rational certificate. No numerical optimizer, floats or external packages."""
from fractions import Fraction as Q

def unit_log(x):
    # 1 <= x <= 2; 18 positive terms + geometric tail with smallest omitted denominator.
    assert 1<=x<=2
    t=(x-1)/(x+1)
    s=2*sum((t**(2*i+1)/(2*i+1) for i in range(18)),Q(0))
    return s,s+2*t**37/(37*(1-t*t))
LN2=unit_log(Q(2))
def logs(x):
    assert x>0
    x=Q(x); k=0
    while x<1: x*=2; k-=1
    while x>2: x/=2; k+=1
    a,b=unit_log(x);lo,hi=LN2 if k>=0 else LN2[::-1]
    return a+k*lo,b+k*hi

B=(116,6,7,3)
def factors(x): return (x,x-1,2*x-1,3*x-2)
def lower(a,b):
    return a-1-sum(n*logs(max(abs(l),abs(r)))[1] for n,l,r in zip(B,factors(a),factors(b)))/200
def deriv(x):
    return 1-sum(n/(x-r) for n,r in zip(B,map(Q,(0,1,Q(1,2),Q(2,3)))))/200
def million_lower(x):return x.numerator*10**6//x.denominator
boxes=[(3991,3992),(6019,6020),(7439,7440),(10816,10817)]
for l,r in boxes:
    a,b=Q(l,10000),Q(r,10000)
    assert deriv(a)<0<deriv(b)
    value=lower(a,b)
    print("critical bracket",str(a),str(b),"floor(10^6 * lower bound)",million_lower(value))
    assert value>Q(3,1000)
assert deriv(Q(16))>0
ff=lower(Q(16),Q(16))
value=3*ff+Q(116,200)*logs(Q(100))[0]
print("3 f(16) + (29/50) ln 100; floor(10^6 * lower bound)",million_lower(value))
assert value>Q(4207,100)
print("PASS: P >= 100 implies w >= 43 for at least three Gram roots >=16.")
