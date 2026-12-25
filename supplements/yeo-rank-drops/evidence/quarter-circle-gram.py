"""Exact boundary-circle cover for the all-degree quarter-shift trace facet. Floating radial candidates and affine-profile selections have no correctness role."""
import json,sys,functools,math
from collections import Counter
from decimal import Decimal as D, localcontext,ROUND_FLOOR
from fractions import Fraction as F
class I:
 N=10**12
 __slots__=['l','h']
 def __init__(s,a,b=None):
  if b is not None:s.l,s.h=a,b;return
  if isinstance(a,I):s.l,s.h=a.l,a.h;return
  if isinstance(a,int):s.l=s.h=a*s.N;return
  q=F(str(a))*s.N;s.l=q.numerator//q.denominator;s.h=-(-q.numerator//q.denominator)
 def __add__(a,b):b=I(b);return I(a.l+b.l,a.h+b.h)
 __radd__=__add__
 def __neg__(a):return I(-a.h,-a.l)
 def __sub__(a,b):return a+-I(b)
 def __rsub__(a,b):return I(b)+-a
 def __mul__(a,b):
  b=I(b);p=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h];return I(min(p)//a.N,-(-max(p)//a.N))
 __rmul__=__mul__
 def __truediv__(a,b):
  b=I(b);assert b.l>0;return a*I(a.N**2//b.h,-(-a.N**2//b.l))
 def ln(a):
  assert a.l>0
  return I(log(a.l)-1000,log(a.h)+1000)
 def split(a):
  c=(a.l+a.h)//2;return I(a.l,c),I(c,a.h)
 def __str__(a):return str(a.l/I.N)+'..'+str(a.h/I.N)
@functools.lru_cache(4097)
def base(j):
 with localcontext() as ctx:
  ctx.prec=60;return int(((D(j)/4096).ln()*D(I.N)).to_integral_value(rounding=ROUND_FLOOR))
def log(k):
 # floor-log approximation with explicit error < 1e-9 via log(1+u)=u-u²/2 + [0,u³/3].
 assert k>0
 n=k;d=I.N;e=n.bit_length()-d.bit_length()
 if e>0:d<<=e
 elif e<0:n<<=-e
 if n<d:n*=2;e-=1
 assert d<=n<2*d and abs(e)<512
 j=4096*n//d;v=4096*n-j*d;de=j*d
 return base(j)+base(8192)*e+I.N*(2*v*de-v*v)//(2*de*de)
def up_ln_abs(re,im):
 k=max(re.l**2,re.h**2)+max(im.l**2,im.h**2)
 if k==0:return I(-10**20,-10**20)
 return I((k+I.N-1)//I.N,(k+I.N-1)//I.N).ln()/2
def abslog(P,z):
 re=I(P[0]);im=I(0)
 for a in P[1:]:
  re,im=re*z[0]-im*z[1]+a,re*z[1]+im*z[0]
 return up_ln_abs(re,im)
# Exact hardcoded cyclotomic polynomial, via integer division t^n-1 / product earlier factors.
from functools import cache
@cache
def poly(n):
 q=[1]+[0]*(n-1)+[-1]
 for d in range(1,n):
  if n%d: continue
  p=poly(d);w=[]
  for i in range(len(q)-len(p)+1):
   k=q[i];w.append(k)
   for j,a in enumerate(p):q[i+j]-=k*a
  assert not any(q);q=w
 return q

from fractions import Fraction as Q
from functools import lru_cache
def certify():
 beta=I('.18');gamma=I(0); E=[I('.10'),I('.023'),I('.069'),I('.014')];ps=[(poly(n),wt) for n,wt in zip([1,4,6,10], E)]; G=[]
 ln2=I(2).ln(); a=I('.562');b=I('.06902');c=I('.03172');p=I('.730');wt=I('.286')
 def f(t):return t-1-a*t.ln()-b*(t-1).ln()-c*(2*t-1).ln()
 def df(t):return 1-a/t-b/(t-1)-2*c/(2*t-1)
 C=I('2.0445').l
 lines=[(I(0),I(0)),(p,I(0))]
 for t in map(I,['1.55','1.675','1.8','1.925','2.05','2.175','2.3','2.425','2.55','2.675','2.8','2.925','3.05','3.175','3.3','3.425','3.55','3.675']):
  s=t*df(t);v=f(t)-s*t.ln();assert s.l>0 and s.h<=I(3).l and v.h<0;lines.append((s,v))
 assert (df(I(16))-I(3)/16).l>0 and (df(I(16))-I('.20')-I('.758')).l>0
 G.append((wt,lines))
 # Numerical selection of rational ring boundaries/affine underestimators is heuristic; verified without use of their accuracy.
 base=lambda a:(a.l+a.h)/(2*I.N)
 cuts={100000000,400000000,600000000,1000000000,2000000000,4000000000}
 for _,lines in G:
  fp=[(base(s),base(v)) for s,v in lines]
  for k,(s,v) in enumerate(fp):
   for ss,vv in fp[:k]:
    if s==ss:continue
    u=(vv-v)/(s-ss)
    if 0<u<2*math.log(4) and max(t*u+b for t,b in fp)<s*u+v+0.000001:cuts.add(round(math.exp(u/2)*10**8))
 cuts=sorted(cuts); assert cuts[0]==100000000 and cuts[-1]==4000000000
 # branch in cos(theta) via half-angle endpoint bounds; symmetric real coefficients cover LHP too.
 @lru_cache(100000)
 def bound(r,sg,lo,hi):
  rr=I(Q(r,10**8));N=I.N
  def xy(t):
   den=N*N+t*t;return N*(N*N-t*t)//den,2*N*N*t//den
  x0,y0=xy(lo);x1,y1=xy(hi);re=sg*rr*I(x1,x0+1);im=rr*I(y0,y1+1)
  z=up_ln_abs(4+re,im)/ln2-beta*re-gamma*rr.ln()
  for pol,wt in ps:z=z+wt*abslog(pol,(re,im))
  return z.h
 rings=leaves=depth=0; best=-10**24
 for lo,hi in zip(cuts,cuts[1:]):
  rings+=1; um=math.log(lo*hi/1e16); sel=[(wt,max(lines,key=lambda l:base(l[0])*um+base(l[1]))) for wt,lines in G]
  # For the outer annulus use global affine minorant to the continuation of h at ln16.
  if lo>=400000000:
   u16=I(16).ln();h16=max((s*u16+v).l for s,v in lines)
   x0=I(Q(lo,10**8)**2); slope=I('.20')*x0;sel=[(wt,(slope,I(h16,h16)+I('.20')*(x0-16)-slope*x0.ln()))]
  for r in (lo,hi):
   u=2*I(Q(r,10**8)).ln();cost=sum((wt*(s*u+v) for wt,(s,v) in sel),I(0)).l
   for sg in (-1,1):
    todo=[(0,I.N,0)]
    while todo:
     l,h,lev=todo.pop();ub=bound(r,sg,l,h)-cost
     if ub<C:leaves+=1; depth=max(depth,lev);best=max(best,ub);continue
     assert lev<28,(r,sg,lev,ub,C);mid=(l+h)//2;todo.extend([(l,mid,lev+1),(mid,h,lev+1)])
 # For r>=40, log2(4+r)<=r, log(r+1)<=r and the outer h term dominates.
 coef=Q(1)+Q('.18')+Q('.1')+2*Q('.023')+2*Q('.069')+4*Q('.014');assert 40*coef<Q('.286')*Q('.20')*(40**2-16) and coef<80*Q('.286')*Q('.20')
 print('global', 'rings',rings,'endpoint leaves',leaves,'angular depth',depth,'certified ub,scaled',best,'strict threshold',C,flush=True)

certify()
