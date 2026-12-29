"""Independent exact audit of the four-root plus one pure matched OLS3 witness.
No search code or candidate-generation dependency. Python standard library only.
CRT via separate quadratic arithmetic, then verify the Lagrange functional.
"""
from itertools import product, combinations
from fractions import Fraction as F
from math import gcd

GRID=list(product(range(3),repeat=4))
TARGET={27*a+9*b+3*((a+b)%3)+(a+2*b)%3 for a,b in product(range(3),repeat=2)}
RES={12:1,19:1,21:1,31:2,36:1}
PT=62
# Independent literal transcription; coefficients low to high in t.
FACT=[ [(-1,0,2,2),(1,-1,-1,2),(2,0,2,2)],
       [(2,2,2,0),(1,0,0,0),(0,1,0,0)],
       [(1,0,0,0),(-1,0,0,1),(2,0,0,0)],
       [(1,0,0,0),(0,1,1,1),(0,0,2,2)] ]

def pmul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def rem(p,f):
    a=list(p)
    while len(a)>=len(f):
        v=a.pop();n=len(a)-len(f)+1
        for j,u in enumerate(f[:-1]):a[n+j]-=v*u
    return tuple(a+[0]*(len(f)-1-len(a)))

# Solve for the exact CRT functional instead of assuming the expression above.
# On degree <4, vectors of reductions are t^0:(1,0,1,0),
# t^1:(0,1,0,1), t²:(−1,3,−1,−1), t³:(−3,8,1,0).
# In fact weights are (1/4, 1/4, -1/4, -1/4).
def lam(p):
    a,b=rem(p,[1,-3,1]);c,d=rem(p,[1,1,1])
    return F(a+b-c-d,4)
assert [lam([0]*i+[1]) for i in range(4)]==[0,0,1,1]
f=[1,-2,-1,-2,1]
assert pmul([1,-3,1],[1,1,1])==f
assert 9-4==5 and 1-4==-3 # nonzero discriminants
# Their only possible common root (difference 4t) is 0, not a root.
for i in range(13):
    p=[0]*i+[1]
    assert lam(p)==sum(x*y for x,y in zip([0,0,1,1],rem(p,f)))
assert len(TARGET)==9 and 31 in TARGET and PT in TARGET and 31!=PT
assert all(i not in TARGET for i,v in RES.items() if v==1)
assert sum(v*v for v in RES.values())==8
core=[];full=[];lift=[]
for p,idx in enumerate(GRID):
    pol=[1]
    for v,i in zip(FACT,idx):pol=pmul(pol,v[i])
    n=lam(pol);assert n.denominator==1
    core.append(int(n));x=n+2*(p==PT);t=int(p in TARGET);r=RES.get(p,0)
    assert (x-2*t-r)%4==0,(p,x,t,r)
    full.append(int(x));lift.append(int((x-2*t-r)//4))
assert len(full)==81
# At first puncture 31, absorb the residual's +2 into the correction:
r4={p:r for p,r in RES.items() if p!=31}
for p,x in enumerate(full):
    s1=int(p in TARGET and p!=31)
    s2=int(p in TARGET and p not in (31,PT))
    assert (x-2*s1-r4.get(p,0))%4==0
    assert (core[p]-2*s2-r4.get(p,0))%4==0
assert sum(v*v for v in r4.values())==4
# AGL(2,3) double transitivity: exhaustive construction of every ordered
# target pair by source (1,0),(2,0). Each of the four projective linear
# forms is transformed into a nonzero scalar times one of those forms;
# adding the translation gives independent coordinate relabelings.
forms=[(1,0),(0,1),(1,1),(1,2)]
images=set();perms=set()
for A,B,C,D in product(range(3),repeat=4):
    if (A*D-B*C)%3==0:continue
    # g(x,y) = (A*x+B*y+u, C*x+D*y+v)
    directions=[]
    for h,k in forms:
        transformed=((h*A+k*C)%3,(h*B+k*D)%3)
        matches=[(i,scalar) for i,(l,m) in enumerate(forms) for scalar in (1,2)
                 if ((scalar*l)%3,(scalar*m)%3)==transformed]
        assert len(matches)==1
        directions.append(matches[0])
    assert len({i for i,_ in directions})==4
    for u,v in product(range(3),repeat=2):
        transformed=[]
        for idx in GRID:
            y=tuple((scalar*idx[i]+h*u+k*v)%3 for (h,k),(i,scalar) in zip(forms,directions))
            transformed.append(27*y[0]+9*y[1]+3*y[2]+y[3])
        assert len(set(transformed))==81
        assert {transformed[i] for i in TARGET}==TARGET
        images.add((transformed[31], transformed[PT]))
        perms.add(tuple(transformed))
assert len(images)==72 and len(perms)==432
print('Quadratic CRT, 13 monomials and all 81 entries pass. Residual energy=8; full lifts: maxabs',max(map(abs,lift)),'l1',sum(map(abs,lift)),'l2 squared',sum(z*z for z in lift))
print('Residual',RES,'rank-one coordinate',PT)
print('Every root is simple. Lagrange coefficients are lambda_i=(r_i−1)/f’(r_i) for f(t)=t^4−2t³−t²−2t+1; none zero as f(1)=−3.')
print('Thus core has four simple tensors in C, full has at most five. At puncture 31, residual energy4 with same full tensor; at punctures 31 and 62, remove the pure summand, leaving energy4 and at most four terms.')
print('432 target symmetries cover all 72 ordered distinct pairs.')
print('FULL MATRIX',full)
print('LIFT MATRIX',lift)

# A completely real witness follows by replacing just one quadratic by a
# real-rooted congruent polynomial. All integral coordinate congruences
# survive; no density/numerical approximation claim is used.
g1=[1,-3,1];g2=[-3,1,1]
fr=pmul(g1,g2)
assert fr==[-3,10,-5,-2,1]
assert all((x-y)%4==0 for x,y in zip(fr,f))
assert 9-4==5 and 1+12==13
assert sum(g1)==-1 # difference 4t-4 makes common root t=1 impossible.
def lamR(p):
    a,b=rem(p,g1); c,d=rem(p,g2)
    return F(b-d,4)
assert [lamR([0]*i+[1]) for i in range(4)]==[0,0,1,1]
for i in range(13):
    p=[0]*i+[1]
    assert lamR(p)==sum(x*y for x,y in zip([0,0,1,1],rem(p,fr)))
real_full=[];real_lift=[]
for p,idx in enumerate(GRID):
    pol=[1]
    for v,i in zip(FACT,idx):pol=pmul(pol,v[i])
    h=lamR(pol);assert h.denominator==1
    x=h+2*(p==PT);t=int(p in TARGET);r=RES.get(p,0)
    assert (x-2*t-r)%4==0
    assert (x-2*int(p in TARGET and p!=31)-r4.get(p,0))%4==0
    assert (h-2*int(p in TARGET and p not in (31,PT))-r4.get(p,0))%4==0
    real_full.append(int(x));real_lift.append(int((x-2*t-r)//4))
assert len(real_full)==81
print('REAL variant f=(t²−3t+1)(t²+t−3): 4 distinct REAL roots with discriminants5,13. CRT coefficients (b-d)/4; all 81 full and both punctured congruences PASS. Full lifts maxabs',max(map(abs,real_lift)),'l1',sum(map(abs,real_lift)),'l2 squared',sum(z*z for z in real_lift))
