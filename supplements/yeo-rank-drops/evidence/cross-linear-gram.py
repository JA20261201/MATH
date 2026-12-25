"""Five-linear-factor Gram auxiliary, conservative exact bounds. Python 3."""
from fractions import Fraction as Q
from pathlib import Path
import runpy, sys
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
lib=runpy.run_path(str(base/'four-kernel-gram.py'))
ln=lib['logs']
WA=[(579930,1,0),(31700,1,-1),(30985,2,-1),(13106,3,-2),(1236,5,-3)]
C=Q(3,5)
def cost(x,side):
    return x-1-sum(Q(w,10**6)*ln(a*x+b)[side] for w,a,b in WA)
def slope(x):
    return 1-sum(Q(w*a,10**6)/(a*x+b) for w,a,b in WA)
def dp(x):return slope(x)-C/x
# All real roots of the factors are <=1, so (f−C ln x)''>0 on (1,infty).
l,u=Q(10001,10000),Q(2)
assert dp(l)<0<dp(u)
while u-l>Q(1,10**8):
    m=(l+u)/2
    if dp(m)<0:l=m
    else:u=m
lb=cost(u,1)-(u-l)-C*ln(u)[1] # logarithmic factors all increasing in bracket
assert lb>Q(1,1000)
s=cost(Q(16),1); der=slope(Q(16))
assert s>Q(13144298219,10**9)
assert der-C/16>Q(92,100)
assert der-(Q(16,9)-Q(76,100))/16>Q(895,1000)
assert Q(1,2)/ln(Q(3,2))[0] < C+Q(76,100)
assert (Q(3,2)**2 >= 2*Q(3,2)-1 and Q(3,2)**5 >= (3*Q(3,2)-2)**2
        and Q(3,2)**4 >= 5*Q(3,2)-3)
coeff=Q(579930+31700+2*30985+4*1236,10**6)+Q(5*13106,2*10**6)
assert coeff<Q(76,100)
print('f(x)-.60 ln x min >',int(lb*10**6),'/1e6; stationary interval',l,u)
print('f(16) >',int(s*10**9),'/1e9; f\'(16) =',der)
print('direct and angular derivative remainders > .92 and .895; large-x log coefficient',coeff)
assert Q(1,2)/ln(Q(3,2))[0]<Q(13,10)
assert 2**8>=3**5 and 2**2>=4 and 2**3>=7
midcoeff=coeff-Q(31700,10**6)
farcoeff=(Q(579930+31700+2*13106+3*1236,10**6)+Q(8*30985,5*10**6))
assert midcoeff==Q(679609,10**6) and farcoeff==Q(691126,10**6)
assert max(midcoeff,farcoeff)<Q(7,10)
assert der*16*ln(Q(16))[0]>cost(Q(16),0)
print("f >= h + .06 log-plus; improved norm coefficient 1.40 times ln 2")
