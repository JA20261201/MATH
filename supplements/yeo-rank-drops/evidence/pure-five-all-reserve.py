"""Pure g=5, c<=6 at d=4,q=32. Exact arithmetic; no matrix sampling."""
from fractions import Fraction as F
from functools import cache
Q=lambda s:F(str(s))
def series(t):
    n=16
    a=sum(2*t**(2*k+1)/(2*k+1) for k in range(n))
    return a,a+2*t**(2*n+1)/((2*n+1)*(1-t*t))
L2,H2=series(F(1,3))
@cache
def logs(u):
    x=F(u)
    assert x>=1
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    t=(x-2**k)/(x+2**k)
    a,b=series(t)
    return a+k*L2,b+k*H2
def middle(w,P):
    return w-5*Q('13.144298219')-Q('.579930')*logs(P)[0]
def upper(w,P):
    return min(middle(w,P),
        w-5*Q('13.184094164')-Q('.548958')*logs(P)[0],
        w-5*Q('13.23645')-Q('.4591')*logs(P)[0])
# From w <=74 and P >=4**L, and w>=5 f(16)+b lnP, L<=10.
assert middle(74,4**11)<0
def enum(j2):
    out=set()
    for c in range(7):
        # L>=5+j-c implies j<=11.
        for j in range(1,12):
            for L in range(max(0,5+j-c,10-2*c+j+j2),11):
                # D0=0 and D+10-L<=0 at m=0,x=2
                top=min(74-max(0,c-j),(138+L)//2)
                for w in range(0,top+1):
                    if upper(w,(c+1)**2*4**L)>=0:out.add((c,j,w,L))
    return out
e0=enum(0)
assert max(j for _,j,_,_ in e0)==3
e1=enum(1)
assert e1=={(4,1,71,4),(5,1,70,2),(6,1,69,0),(6,1,69,1),(6,2,69,1),(6,2,70,2),(6,3,70,2)}
assert all(c+w==75 for c,j,w,L in e1 if j==1)
# Force 7 equal signed columns/rows in the other cases.
assert middle(69,4*9**2)<0 and middle(70,16*10**2)<0
B=Q('.42')
assert middle(69,196)<B and middle(70,784)<B
fprime=1-Q('.579930')/16-Q('.031700')/15-Q('.030985')*2/31-Q('.013106')*3/46-Q('.001236')*5/77
assert fprime>Q('.95')
for low,high,d,b,lam in [('0','.14','.39','1.43','2.014'),('.14','.28','.55','1.28','1.595'),('.28','.42','.67','1.15','1.264')]:
    low,high,d,b,lam=map(Q,(low,high,d,b,lam))
    assert Q('.95')*d*d>=high
    assert Q('.60')*logs(lam)[0]>B-low
    assert lam*(1+d*d/(16-lam))<b*b
    assert 3*(7-(d*d+b*b+3*b))>(5*d/2)**2
print('PASS pure g=5 local, 0<=c<=6, all R; coarse j<=3; seven exact refined tuples')
print(sorted(e1))
print('PASS determinant barrier, split-budget numerical-range bound on all unit vectors')
# c>=7: w<69 excluded using G>=64; for w>=71 use L>=2w-138.
assert middle(68,64)<0 and middle(71,64*4**4)<0
assert Q('.579930')*logs(16)[0]>1
# w=70: L>=2, and G<1600. Thus c<=8, H<=9 on one side.
# w=69: one side H<=16. For H>=14, B<.42.
assert middle(69,17**2)<0 and middle(69,14**2)<Q('.42')
assert middle(69,64)<Q('.87')
# Rational lower bound f(y): for 0<x<1 use -ln(1/x).
def loghi(x):
    x=F(x)
    if x<1:return -logs(1/x)[0]
    return logs(x)[1]
def flow(y):
    return y-1-sum(a*loghi(abs(b)) for a,b in zip(map(Q,('.579930','.031700','.030985','.013106','.001236')),(y,y-1,2*y-1,3*y-2,5*y-3)))
def fder(y):
    return 1-Q('.579930')/y-Q('.031700')/(y-1)-2*Q('.030985')/(2*y-1)-3*Q('.013106')/(3*y-2)-5*Q('.001236')/(5*y-3)
B=Q('.87')
bounds=[('.28','2.48','1.58'),('.40','2.38','1.56'),('.48','2.28','1.53'),('.56','2.17','1.49'),('.62','2.06','1.46'),('.68','1.95','1.42'),('.74','1.83','1.38'),('.79','1.71','1.34'),('.83','1.58','1.29'),('.88','1.44','1.24'),('.92','1.28','1.17'),('.96','1.13','1.10')]
for i,(d,lam,b) in enumerate(bounds):
    low=B*i/12;high=B*(i+1)/12;d,lam,b=map(Q,(d,lam,b))
    assert Q('.95')*d*d>=high
    assert Q('.60')*logs(lam)[0]>B-low or (fder(lam)>0 and flow(lam)>B-low)
    assert lam*(1+d*d/(16-lam))<b*b
    assert 4*(8-(d*d+b*b+3*b))>(5*d/2)**2
print('PASS arbitrary c>=7: only w=69,70; validated twelve sector bounds for joint norm-angle <8')
