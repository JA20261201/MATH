"""Independent plane certificate: complex rational *midpoints*, derivative bounds on arcs, rational log bounds. Standard Python only."""
from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
N=10**10
floor=lambda q:q.numerator//q.denominator
ceil=lambda q:-floor(-q)
@lru_cache(None)
def logtab(k):
 x=Q(k,256);v=(x-1)/(x+1);m=16
 a=2*sum(v**(2*i+1)/(2*i+1) for i in range(m))
 b=a+2*v**(2*m+1)/((2*m+1)*(1-v*v))
 return Q(floor(a*N),N),Q(ceil(b*N),N)
def ln(x):
 assert x>0
 e=x.numerator.bit_length()-x.denominator.bit_length()
 y=x/Q(2)**e
 if y<1:e-=1;y*=2
 assert 1<=y<2
 j=floor(y*256);u=256*y/j-1
 a,b=logtab(j);c,d=logtab(512)
 l=e*(d if e<0 else c)+a+u-u*u/2
 h=e*(c if e<0 else d)+b+u-u*u/2+u**3/3
 return Q(floor(l*N),N),Q(ceil(h*N),N)
def up_sqrt(x):
 return Q(isqrt(floor(x*N*N))+1,N)
A,B,C=map(Q,['.562','.06902','.03172'])
def dF(t):return 1-A/t-B/(t-1)-2*C/(2*t-1)
def lowerf(t):return t-1-A*ln(t)[1]-B*ln(t-1)[1]-C*ln(2*t-1)[1]
lines=[(Q(0),Q(0)),(Q('.73'),Q(0))]
for j in range(18):
 t=Q('1.55')+Q(j,8);a=t*dF(t);b=lowerf(t)-a*ln(t)[1]
 assert a>=0 and a<=3 and b<0
 # Valid even if a true intercept is positive: deliberately rounded-down intercept.
 lines.append((a,b))
h16=max(a*ln(Q(16))[0]+b for a,b in lines)
assert dF(Q(16))-Q('.2')>Q('.758') and dF(Q(16))-Q(3,16)>Q('.758')
def under(l,h):
 if l>=4:
  x=l*l;sl=Q('.2')*x;return sl,h16+Q('.2')*(x-16)-sl*ln(x)[1]
 # At the midpoint selection is just heuristic; exact rational lower bound anywhere in the annulus.
 u=ln(l*h)[0];return max(lines,key=lambda pair:pair[0]*u+pair[1])
# Fixed radial partition, independent of first checker's estimated line crossings.
cuts=[Q(1)+Q(i,64) for i in range(67)]+[Q('2.1'),Q('2.2'),Q('2.4'),Q('2.7'),Q(3),Q('3.5'),Q(4),Q(5),Q(7),Q(10),Q(20),Q(40)]
assert cuts==sorted(set(cuts)) and cuts[0]==1
D=[([1,4],None),([1,-1],Q('.1')),([1,0,1],Q('.023')),([1,-1,1],Q('.069')),([1,-1,1,-1,1],Q('.014'))]
# Tail: |4+z|<=2^r (r>=40); ln(r+1)<=r; all auxiliary roots have modulus 1.
coef=1+Q('.18')+sum(w*(len(P)-1) for P,w in D if w)
assert coef*40-Q('.286')*Q('.20')*(40**2-16)<0 and coef<Q('.286')*Q('.20')*80
def certify():
 depth=leaves=0;worst=Q(-1000); ln2L,ln2H=logtab(512)
 for l,h in zip(cuts,cuts[1:]):
  sl,off=under(l,h)
  for r in [l,h]:
   charge=Q('.286')*(sl*2*ln(r)[0]+off)
   # |P'| on a circle arc is at most sum j |a_j| r^(j-1).
   deriv=[sum(abs(c)*j*r**(j-1) for j,c in enumerate(reversed(P)) if j) for P,_ in D]
   for sign in [-1,1]:
    stack=[(Q(0),Q(1),0)]
    while stack:
     x,y,n=stack.pop();v=(x+y)/2
     X=sign*r*(1-v*v)/(1+v*v);Y=2*r*v/(1+v*v)
     rad=(y-x)*r # arc length from midpoint bounded by 2r*halfwidth
     S=-Q('.18')*(X-rad)-charge
     for K,((P,w),d) in enumerate(zip(D,deriv)):
      a,b=Q(0),Q(0)
      for j in P:a,b=a*X-b*Y+j,a*Y+b*X
      M=up_sqrt(a*a+b*b)+d*rad;hi=ln(M)[1]
      S+=hi/(ln2L if hi>=0 else ln2H) if w is None else w*hi
     if S<Q('2.0445'):depth=max(depth,n);leaves+=1;worst=max(S,worst);continue
     assert n<=23,(r,sign,v, n)
     stack.extend([(x,v,n+1),(v,y,n+1)])
 print('Plane proof: 1 disk;',len(cuts)-1,'annuli;',leaves,'arc leaves; depth',depth,'strict upper (1e-10 units)',ceil(worst*N), 'target',20445000000,'; analytic tail r>=40')
certify()
