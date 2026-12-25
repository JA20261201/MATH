"""Independent outward integer replay for the defective g=4 local theorem.
No third party libraries; no call/import to the candidate verifier.
The rational lower threshold s is from Four-Kernel-Gram-Barriers.md.
"""
from fractions import Fraction as Q
from math import isqrt
from functools import cache
from collections import Counter

s=Q(13184094164,10**9); b=Q(548958,10**6)
polys=((1,0),(1,-1),(2,-1),(3,-2),(5,-5,1),(7,-8,2),(11,-12,3))
weights=[Q(i,10**6) for i in (548958,32597,48826,7381,1063,142,137)]
def horner(coeff,x):
    ans=0
    for v in coeff: ans=ans*x+v
    return ans
def der(p,x):return horner([(len(p)-i-1)*a for i,a in enumerate(p[:-1])],x)
def df(x):return 1-sum(w*Q(der(p,x),horner(p,x)) for w,p in zip(weights,polys))
def atanhlog(x):
    y=(x-1)/(x+1); term=y; sm=Q(0)
    for i in range(12):
        sm+=term/(2*i+1);term*=y*y
    return 2*sm,2*(sm+term/(25*(1-y*y)))
l2lo,l2hi=atanhlog(Q(2))
@cache
def ln(x):
    k=x.bit_length()-1; t=Q(x,1<<k); a,d=atanhlog(t)
    return k*l2lo+a,k*l2hi+d
# Upper ceil(2^18 sqrt(x))/2^18 via integer ceiling of real root.
def sqrthi(x):
    n=x.numerator<<36; d=x.denominator; u=isqrt(n//d)
    return Q(u+(u*u*d<n),1<<18)
@cache
def volco(R,rank):
    if rank==1:return Q(R*R)
    k=rank-1; V=Q(R,rank)**rank if R>=16*rank else 16*Q(R-16,k)**k
    side=4*sqrthi(Q(R-16,k))+sqrthi(Q(R*(R-16)))/k
    return R*V*side**(2*k)
def enumerate_profiles():
    # Enumerate fixed parameters without R. Conservative domain 65...72.
    # Feasible positive clipped multiplicities use 2R+2 <=32j and R>=16.
    counts=Counter(); keep=[]; fp=df(16)
    for z in range(40):  # z<=72+1-34=39
      for w in range(65,73):
        p=w+1-z
        if p<34:continue
        for j in range(1,31):
          if 3+p+Q(161,1000)*(22-p)+max(j,z-4)>=63: continue
          e=max(0,4+j-z); G1=(z+1)**2*(16**e)
          if 5*s+b*ln(G1)[0]>w: continue
          for c in range(z+1):
            for R in range(16,16*j):
              rr=R+60-w
              l2=max(0,-((j-2*R-2)//31)); assert 31*l2+j>=2*R+2
              B=max(0,2*e,4+j-c+e,8-2*c+j+l2)
              G=max(G1,((c+1)**2)*(1<<(2*B)))
              slack=w-5*s-b*ln(G)[0]
              if slack<0 or rr<1:continue
              counts['flag-tested']+=1
              u=min(Q(R-16),slack/fp)
              if u*volco(R,rr)>=1<<(4*R+4):keep.append((R,j,c,z,w))
    print('flag candidates tested',counts['flag-tested'])
    print('flag survivors',sorted(keep))
    assert sorted(keep)==[(R,6,10,10,69) for R in range(88,96)]
    return len(keep)
def packet():
    B=69-5*s-b*ln(121)[0]
    f2=1-sum(w*ln(horner(p,2))[1] for w,p in zip(weights,polys))
    assert B<df(16)*Q(47,100) and f2>B and df(2)>0
    assert 5*s+b*ln(289)[0]>69
    assert 22*Q(8047-2200,400)**4<16**5
    delta=Q(47,100); nu=Q(69,100); gamma=Q(57,100); beta=Q(146,100)
    assert nu**2>delta and beta**2>2*(1+delta/((4-nu)**2-2))
    assert 8*gamma-4>(1-gamma**2)*nu
    for lo,hi,t in [(0,Q(53,100),1),(Q(53,100),Q(6,10),Q(85,100))]:
      assert t*t>=1-lo*lo
      assert (4*hi+nu*sqrthi((gamma*hi)**2+t*t))**2+(beta*t)**2<11
    p2=Q(6,10)**2
    assert (-4+nu/2)*p2+nu/2+beta*(1-p2)<0
if __name__=='__main__':
    n=enumerate_profiles();packet()
    print('all surviving flag parameter tuples excluded by weighted packet; no physical matrix remains.')
