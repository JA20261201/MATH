from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
B=1<<32; S=1<<34; K=1024
def ce(a,b):return -((-a)//b)
def log_bounds(x):
 z=(x-1)/(x+1);c=22; l=2*sum((z**(2*i+1)/(2*i+1) for i in range(c)),F(0));u=l+2*z**(2*c+1)/((2*c+1)*(1-z*z))
 return l.numerator*S//l.denominator,ce(u.numerator*S,u.denominator)
L2,U2=log_bounds(F(2));tab=[log_bounds(F(K+j,K))[1] for j in range(K)]
@lru_cache(maxsize=65536)
def lg(a,b):
 e=a.bit_length()-b.bit_length()
 if e>=0: u,v=a,b<<e
 else:u,v=a<<(-e),b
 if u<v: u*=2;e-=1
 j=(u-v)*K//v
 return (e*(U2 if e>=0 else L2)+tab[j]+ce(S*(u*K-v*(K+j)),v*(K+j)))
def mul(x,y):
 a,b=x;c,d=y;pr=[a*c,a*d,b*c,b*d];return min(pr)//B,ce(max(pr),B)
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[1],x[1]-y[0]
def polyrect(P,x,y):
 a=(P[0]*B,P[0]*B);b=(0,0)
 for p in P[1:]:
  a,b=add(sub(mul(a,x),mul(b,y)),(p*B,p*B)),add(mul(a,y),mul(b,x))
 return a,b
def pol(P,x,y):
 a,b=polyrect(P,x,y);return max(-a[0],a[1])**2+max(-b[0],b[1])**2
P=[[1,0],[1,-1],[1,-2,2],[1,-2,2,-1],[1,-2,1,2,-1,1]]
W=[11270,151491,11445,21121,1014]; beta=118200
def trygradient(l,r,f,g):
 x=(l,r);y=(f,g);xc=(l+r)//2;yc=(f+g)//2
 ax=(-2*beta*r,-2*beta*l);ay=(-2*beta*g,-2*beta*f)
 L=0
 for w,p in zip([10**6]+W,[[1,4]]+P):
  a,b=polyrect(p,x,y)
  denlo=max(0,a[0],-a[1])**2+max(0,b[0],-b[1])**2
  if denlo==0:return False
  denhi=max(-a[0],a[1])**2+max(-b[0],b[1])**2
  c,d=polyrect([u*(len(p)-1-i) for i,u in enumerate(p[:-1])],x,y)
  def quot(h,i):
   return (h*B*B//(denhi if h>=0 else denlo),ce(i*B*B,(denlo if i>=0 else denhi)))
  h,i=quot(*add(mul(c,a),mul(d,b)));ax=add(ax,(w*h,w*i))
  h,i=quot(*sub(mul(c,b),mul(d,a)));ay=add(ay,(w*h,w*i))
  L+=w*lg(pol(p,(xc,xc),(yc,yc)),(16 if p==[1,4] else 1)*B*B)
 upper=L*B**2+2*S*(max(-ax[0],ax[1])*(r-xc)+max(-ay[0],ay[1])*(g-yc))
 return upper<=2*beta*S*(xc*xc+yc*yc)
Q=[(-4*B,4*B,0,4*B,0)];nodes=0;hist=Counter()
while Q:
 l,r,f,g,n=Q.pop(); nodes+=1
 rad=max(0,l,-r)**2+f*f
 s=lg(max(abs(l+4*B),abs(r+4*B))**2+g*g,16*B*B)*10**6
 for w,p in zip(W,P):
  a=pol(p,(l,r),(f,g))
  if not a: raise AssertionError('zero-width polynomial cover')
  s+=w*lg(a,B*B)
 if s*B**2<=2*beta*rad*S or (n>=5 and trygradient(l,r,f,g)):
  hist[n]+=1;continue
 assert n<33,(n,l/B,r/B,f/B,g/B,s/S/1e6)
 x=(l+r)//2;y=(f+g)//2
 Q.extend((a,b,c,d,n+1) for a,b in [(l,x),(x,r)] for c,d in [(f,y),(y,g)])
print('nodes',nodes,'leaves',sum(hist.values()),'levels',dict(sorted(hist.items())))
