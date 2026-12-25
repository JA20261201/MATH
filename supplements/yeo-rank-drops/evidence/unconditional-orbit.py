from fractions import Fraction as Q
def at(x):
    t=(x-1)/(x+1); assert 0<=t<=Q(1,3)
    s=2*sum(t**(2*i+1)/(2*i+1) for i in range(36))
    return s,s+2*t**73/(73*(1-t*t))
def ln(x):
    x=Q(x); assert x>=1; k=0
    while x>=2:x/=2;k+=1
    l,h=at(x); a,b=at(Q(2));return l+k*a,h+k*b
def L(x):return ln(x)[0]
def U(x):return ln(x)[1]
Fprime=1-sum(a*dx/Q(x) for a,dx,x in [(Q(4591,10000),1,16),(Q(247,10000),1,15),(Q(874,10000),2,31),(Q(113,10000),3,47),(Q(113,10000),155,1201)])
ell,cap,eta=Q(54,100),Q(76,100),Q(58,100)
deg=1+Q(146,288)
x0=Q(16,9)
# Majorant on r<=4/3; then exterior maximum principle for P(z)/z^434.
# phi=max(.54*u,tangent to exp u-1-.76u at x1), slope s=.835.
s=Q(167,200); x1=s+cap
assert x1>1 and s>ell
def tg(x):
    return x1-1-cap*U(x1)+s*L(x/x1)
k=Q(74,1000)
assert Q(1194,576)-2<k
assert Q(1360,576)-2+(eta-2*ell)*L(x0)<k
assert Q(1360,576)-2-2*tg(x0)+eta*U(x0)<k
assert deg/(2*L(2))<2*s-eta
assert Fprime-s/16>Q(909,1000)
assert Fprime-ell/16>Q(928,1000)
print("angular gap < .074 throughout disk and exterior; globally valid U^2 charge > .909; direct charge > .928")
