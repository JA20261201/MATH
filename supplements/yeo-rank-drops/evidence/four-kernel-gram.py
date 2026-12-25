from fractions import Fraction as F
import math
FACT=[(1,0),(1,-1),(2,-1),(3,-2),(5,-5,1),(7,-8,2),(11,-12,3)]
W=[548958,32597,48826,7381,1063,142,137]
def val(p,x):
 s=0
 for a in p:s=s*x+a
 return s
def der(p):return [a*(len(p)-1-i) for i,a in enumerate(p[:-1])]
def logs(x):
 if x<1:
  l,u=logs(1/x);return -u,-l
 k=x.numerator.bit_length()-x.denominator.bit_length()
 if x<2**k:k-=1
 t=(x/F(2**k)-1)/(x/F(2**k)+1)
 def ser(t):
  s=sum(2*t**(2*j+1)/(2*j+1) for j in range(12))
  return s,s+2*t**25/(25*(1-t*t))
 l,u=ser(t); a,b=ser(F(1,3))
 return l+k*a,u+k*b
def fp(x):return 1-sum(F(w,10**6)*val(der(p),x)/val(p,x) for p,w in zip(FACT,W))
# Isolate all positive poles using signs and degree. Quadratics here have two positive real roots.
import sys
def run(FACT0,W0):
 global FACT,W
 FACT,W=FACT0,W0
 # Exact floor(K*root); all coefficients integral, nonnegative real roots.
 K=10**7; poles=set()
 for p in FACT:
  if len(p)==2:
   a,b=p; rr=[(-b*K)//a]
  else:
   a,b,c=p;D=b*b-4*a*c
   assert D>0 and math.isqrt(D)**2!=D and math.gcd(math.gcd(a,b),c)==1 and a>1
   u=math.isqrt(D*K*K)
   rr=[(-b*K-u-1)//(2*a),(-b*K+u)//(2*a)]
  assert all(i>=0 for i in rr);poles.update(rr)
 pts=sorted(poles)+[100*K]
 for a,b in zip(pts,pts[1:]):
  l=a+2;u=b-2
  assert all(val(p,F(l,K))*val(p,F(u,K))>0 for p in FACT)
  assert fp(F(l,K))<0<fp(F(u,K))
  while u-l>1:
   m=(l+u)//2
   if fp(F(m,K))<0:l=m
   else:u=m
  l,u=F(l,K),F(u,K)
  # account for internal critical point of each quadratic in the bounding interval
  def ub(p):
   pts=[l,u]
   if len(p)==3:
    v=F(-p[1],2*p[0])
    if l<v<u:pts+=[v]
   return max(abs(val(p,k)) for k in pts)
  S=l-1-sum(F(w,10**6)*logs(ub(p))[1] for p,w in zip(FACT,W))
  assert S>0,(l,u,float(S))
  print('stationary positive',l,u, int(S*10**9),'/1e9')
 S=F(15)-sum(F(w,10**6)*logs(abs(val(p,F(16))))[1] for p,w in zip(FACT,W))
 print('F16 lower',int(S*10**9),'/1e9, slope',float(fp(F(16))))
 SU=F(15)-sum(F(w,10**6)*logs(abs(val(p,F(16))))[0] for p,w in zip(FACT,W))
  # All poles lie at or below 1. Below 1 the tangent is negative.
 assert max(poles)<=K and fp(F(16))>0 and SU<15*fp(F(16))
 return S
if __name__=='__main__':
 S=run(FACT,W)
 assert 4*S+F(W[0],10**6)*logs(F(64))[0]>F(55019,1000)
