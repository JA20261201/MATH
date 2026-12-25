"""Alternative exact necessary-parameter certificate. V is bounded first, then derive the
minimum possible integral glue L: no actual-L loops or head-product cap. No floats.
"""
from functools import cache
from math import isqrt
from collections import Counter
from fractions import Fraction
Q=Fraction
# dyadic rational bound from log2 via bit length of P^256 (coarser than primary).
# ln 2 > 693147/1000000 by 7 positive atanh terms including k=0.
ln2lo=Q(693147,1000000)
assert ln2lo < 2*sum(Q(1,3)**(2*i+1)/(2*i+1) for i in range(7))
SCALE=10**10
@cache
def lower_ln(P):
    return 693147*(pow(P,256).bit_length()-1)//256 # integer millionths
@cache
def B(w,P):
    return SCALE*w-3*1323645*(SCALE//100000)-4591*lower_ln(P)
@cache
def gram(r,R):
    return 4096*R**r//r**r if r else 65536  # r0 tested via residual argument
@cache
def Tcap(m,R,p):
    if not m:return 0
    # valuation cap = floor log_4(((16m+R+8T)/m)^m).
    # Determine via lengths of numerator/denominator and one exact comparison.
    upper=(16*m+R+8*min(p-14,isqrt(m*R)))**m; denom=m**m
    return ((upper//denom).bit_length()-1)//2
@cache
def mass(R,m,a): return R**m>=4**a*m**m
@cache
def Lplus(m,c,j,R,w,x,q):
    D=2*(m+w-45)+x; packet=max(0,D+2*max(0,c-j))
    a=2*(packet//q)+min(2,packet%q)
    return D,packet,a
def exhaust(q,w):
    n=Counter()
    for R in range(1,320):
      x=1+(q-32)*R//16;r=R+45-w
      if r<0:continue
      Pg=gram(r,R)
      if False:Pg=min(Pg,99)  # independent resultant certificate
      for j in range((2*R+x+q-1)//q,21):
        if R>=16*j:continue
        j2=max(0,(2*R+x-j+q-2)//(q-1))
        for z in range(w-24):
          p=w+1-z
          if 2000*(2+p+max(j,z-3))+322*(18-p)>=1000*(96-x):continue
          e=max(0,3+j-z);P0=(z+1)**2*16**e
          if P0>Pg or 2*(B(w,P0)+(45-w)*SCALE)<x*SCALE:continue
          for c in range(min(z,r)+1):
            Lc=max(2*e,3+j-c+e,2*(3-c)+j+j2)
            Pc=max(P0,(c+1)**2*4**Lc)
            Bc=B(w,Pc)
            if Pc>Pg or 2*(Bc+(45-w)*SCALE)<x*SCALE:continue
            for m in (range(min(R,r-c)+1) if c else (r,)):
              if m>R:continue
              D,Pkt,a=Lplus(m,c,j,R,w,x,q)
              if a and not m:continue
              if not mass(R,m,a) or 108*693147*a*100>Bc:continue
              vmax=min(Tcap(m,R,p),(2074*(m*SCALE+Bc)-116*693147*a*100000)//(1000*SCALE))
              if vmax<Pkt:continue
              # Taking vmax only relaxes the glue lower bound. No V loop.
              while True:
                  L=max(Lc,D+6-vmax)
                  P=max(P0,(c+1)**2*4**L)
                  b=B(w,P)
                  if P>Pg or 2*(b+(45-w)*SCALE)<x*SCALE or 108*693147*a*100>b:break
                  v2=min(vmax,(2074*(m*SCALE+b)-116*693147*a*100000)//(1000*SCALE))
                  if v2<Pkt:break
                  if v2<vmax:
                      vmax=v2
                      continue
                  n['survivors']+=1
                  n['minP']=min(n.get('minP',P),P)
                  if n['survivors']<=2:print('possible',q,w,R,j,z,c,m,L,v2)
                  break
    print('q',q,'w',w,'outer survivors',n['survivors'],'min P',n['minP'],flush=True)
    return n['survivors']
if __name__=='__main__':
    for q in [32,33]:
        for w in (42,):
            exhaust(q,w)
