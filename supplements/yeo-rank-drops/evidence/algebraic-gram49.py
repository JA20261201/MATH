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

B=(547,41,51,5)
def factors(x): return (x,x-1,2*x-1,3*x-2)
def lower(a,b):
    return a-1-sum(n*logs(max(abs(l),abs(r)))[1] for n,l,r in zip(B,factors(a),factors(b)))/1000
def deriv(x):
    return 1-sum(n/(x-r) for n,r in zip(B,map(Q,(0,1,Q(1,2),Q(2,3)))))/1000
def million_lower(x):return x.numerator*10**6//x.denominator
boxes=[(3705,3706),(6315,6316),(7077,7078),(11008,11009)]
for l,r in boxes:
    a,b=Q(l,10000),Q(r,10000)
    assert deriv(a)<0<deriv(b) and lower(a,b)>0
    print("min lower millionth",million_lower(lower(a,b)))
f16=lower(Q(16),Q(16))
result=5*f16+Q(547,1000)*logs(Q(49))[0]
assert result>68
print("objective millionth",million_lower(result))
# Tangent to f(exp y) at ln16: positive slope and negative intercept.
assert deriv(Q(16))>Q(9,10)
assert 15<16*Q(9,10)*logs(Q(16))[0]
print("PASS")
m=16*deriv(Q(16))
for x,w in [(Q(26),70),(Q(23),69)]:
    shell=result+lower(x,x)-lower(Q(16),Q(16))-m*logs(x/16)[1]
    # subtract rigorous upper rather than lower f(16)
    upper16=15-sum(n*logs(abs(v))[0] for n,v in zip(B,factors(Q(16))))/1000
    shell-=upper16-f16
    assert shell>w
    print('largest squared singular value <',x,'at w =',w,'certificate',million_lower(shell))
for p,h in [(49,18),(53,19)]:
    eta=2*(5*Q(1323645,100000)-59)+1+Q(9182,10000)*logs(Q(p))[0]
    assert eta>h
    print('P>=',p,'eta>=',h+1,'certificate',million_lower(eta))
assert Q(91,10)*Q(51,10)**6<2**19
assert Q(91,10)*Q(51,10)**7<2**20
print('pure nil maximum-chain-length necessary >= 7; >=8 if P>=53')
assert Q(88,10)*Q(48,10)**7<2**19
print('At w=69, pure maximum chain length >=8 even if P=49')
