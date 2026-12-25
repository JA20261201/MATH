from fractions import Fraction as F
from functools import lru_cache
def log12(x):
    z=(x-1)/(x+1); z2=z*z; p=z; total=0
    for j in range(44):
        total+=2*p/(2*j+1); p*=z2
    return (total,total+2*p/(89*(1-z2)))
@lru_cache(None)
def log(x):
    x=F(x); k=0
    while x<1: x*=2;k-=1
    while x>=2: x/=2;k+=1
    L,U=log12(x); lo,hi=log12(F(2))
    return (L+k*(lo if k>=0 else hi),U+k*(hi if k>=0 else lo))
u,a,b,c=map(F,('1.339','.45253','.00648','.02495'))
def fp(x): return u-a/x-2*b/(2*x-1)-3*c/(3*x-1)
for i in (262962,412385,519418):
    l=F(i,10**6);h=l+F(1,10**6)
    assert fp(l)<0<fp(h)
    lower=u*l-1-a*log(h)[1]-b*log(max(abs(2*l-1),abs(2*h-1)))[1]-c*log(max(abs(3*l-1),abs(3*h-1)))[1]
    assert lower>F('.00020'); print(i,round(float(lower),9))
alpha=log(F(5,4))[1]/log(4)[0];theta=F(1,2)-alpha
assert theta>u-1 and a*log(5)[0]>F(1,2)+alpha
K=lambda D: D-1-a*log(D)[1]-b*log(2*D-1)[1]-c*log(3*D-1)[1]
beta=F('12.5')+4*alpha-K(16)/2
assert beta<F('6.331')
slo=theta*(8-F('2.5')-log(16)[1])-(1-a-b-c)*log(16)[1]/2-alpha
assert slo>F('.04');print('beta upper',float(beta),'small M margin',float(slo))
for B in (2,4,6,8,10,12,14,16,18,20,22,24):
    d=2**B; D=d*d
    la=log(F(d+1,d)); A0=la[0]/log(d)[1]; A1=la[1]/log(d)[0]
    qlo=(F(1,2)-A1)*D/2 + K(D)/2+A0*d
    qhi=(F(1,2)-A0)*D/2+(D-1-a*log(D)[0]-b*log(2*D-1)[0]-c*log(3*D-1)[0])/2+A1*d
    n=int(qlo-F(1,2));assert int(qhi-F(1,2))==n
    print('b q t',B,B*(2*n+1)//2,n+1)
alpha0=log(F(5,4))[0]/log(4)[1]
th0,th1=F(1,2)-alpha,F(1,2)-alpha0
D=16
def sp(th):return (1+th)*D-a-b*2*D/(2*D-1)-c*3*D/(3*D-1)
Slo,Shi=1+2*th0,1+2*th1
slo,shi=sp(th0),sp(th1)
xmin,xmax=F('13.45'),F('13.51')
assert xmin<1+slo/Shi<=1+shi/Slo<xmax
Hhi=(1+th1)*D-1-a*log(D)[0]-b*log(2*D-1)[0]-c*log(3*D-1)[0]
diff=Slo*(xmin-1-log(xmax)[1])-Hhi-slo*log(xmax/D)[1]
assert diff>F('.9')>2*alpha
assert Hhi-slo*log(16)[0]<0
assert all(Slo*log(M)[0]>=th1*(M-1) for M in (1,2,3,4))
coef=(K(16)+16*th0)/2
assert coef>F('9.524')
print('actual algebraic uplift lower',float(coef),'H-vs-F0 gap lower',float(diff),'zero-tangent at x=1 bound',float(Hhi-slo*log(16)[0]))
# Old resultant certificate supports unit clipping and the second, low-orbit branch.
# max(2x-1,3x-1) bounds here only need x>=1; convex logarithm makes
# (1+theta)x-1-(1+a+2b+2c)log x-c log2 minimal at the bracketed x.
assert Slo*F(5,8)>1
assert all(Slo*F('.52')*log(M)[0]>=th1*(M-1) for M in (1,2,3,4))
k=1+a+2*b+2*c
rlo=k/(1+th1);rhi=k/(1+th0)
ylow=(1+th0)*rlo-1-k*log(rhi)[1]-c*log(2)[1]
assert ylow>F('.29')
assert ((1+th0)*D-1-a*log(D)[1]-b*log(2*D-1)[1]-c*log(3*D-1)[1])>log(D)[1]
assert Hhi + slo*log(F(2,D))[1]<0 and slo>1
print('low orbit log-line gap lower',float(ylow),'M up to four sufficient')

assert all(Slo*F('.52')*log(M)[0]>=th0*(M-1) and 2*F('.52')*log(M)[0]>=F(1,2)*(M-1) for M in (1,2,3))
assert F('.52')*F('1.8')*log(4)[0]>F('1.2')
assert a*log(4)[0]+F('.4')>1
assert 16*log(16)[0]-18*log(9)[1]>0
assert 1+log(F(2,16))[1]<0
assert th0*16>2 and (1+2*th1)<2
print('uniform D>=16 tangent monotonicity and pseudodeterminant splits verified')
