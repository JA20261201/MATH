from math import isqrt
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q

# exact enclosure: ln2 > 693147/10^6; loglo is in units 10^-6

U=10**10
@lru_cache(None)
def loglo(n):
    return 693147*((n**128).bit_length()-1)//128
@lru_cache(None)
def bcap(w,P):
    return min(w*U-4*1323645*100000-4591*loglo(P), w*U-4*131442982190-579930*loglo(P)//100)
@lru_cache(None)
def traceok(R,p,m,v):
    return m==0 and not v or m>0 and (16*m+R+8*min(p-18,isqrt(m*R)))**m>=4**v*m**m
@lru_cache(None)
def schurok(R,m,a):
    return R**m>=4**a*m**m
def run(Rmin,x=2):
  prof=Counter(); Rmaxall=0; pairs=0
  for j in range(1,31):
    Rhi=(32*j-x)//2
    if Rhi<Rmin:continue
    for w in range(54,73):
      for z in range(w-32):
        p=w+1-z
        if 2*(1000*(3+p+max(j,z-4))+161*(22-p)) >= 1000*(128-x): continue
        e=max(0,4+j-z)
        P0=(z+1)**2*16**e
        if P0>=2**24 or 2*(bcap(w,P0)+(60-w)*U)<x*U: continue
        pairs+=1
        rhi=Rhi+60-w; assert rhi>0 and Rhi<=16*rhi
        Ghi=65536*Rhi**rhi//rhi**rhi
        j2=max(0,(2*Rmin+x-j+30)//31)
        for c in range(min(z,rhi)+1):
          for L in range(max(0,2*e,4+j-c+e,2*(4-c)+j+j2),12):
            P=max(P0,(c+1)**2*4**L)
            if P>=2**24 or P>Ghi or (w==55 and P>=64) or (w==56 and P>=400):break
            B=bcap(w,P)
            if 2*(B+(60-w)*U)<x*U:break
            for m in range(max(0,Rmin+60-w) if not c else 0, min(rhi-c,Rhi)+1):
              D=2*m+2*(w-60)+x; D0=max(0,D+2*max(0,c-j))
              v=max(D0,D+8-L); a=2*(D0//32)+min(2,D0%32)
              if not m and (v or a):continue
              if 120*693147*a*100>w*U-4*131442982190-579930*loglo(P)//100 or 108*693147*a*100>B or not schurok(Rhi,m,a):continue
              if v*1000*U>2074*m*U+2000*B-116*693147*a*100000:continue
              if v*1000*U>2074*m*U+2000*(w*U-4*131442982190-579930*loglo(P)//100)-1352*693147*a*10000:continue
              if not traceok(Rhi,p,m,v):continue
              prof[(w,j,c,L,m)]+=1; Rmaxall=max(Rhi,Rmaxall)
    pass
  return prof, pairs

def packet_controls():
    # Same numerical constants for c=7 or 8; B < .209 from ln P >= 8 ln 2
    assert 56-4*Q(13144298219,10**9)-Q(57993,100000)*8*Q(693147,10**6)<Q(209,1000)
    # f'(16)> .95 by direct differentiation of the five linear factors.
    fp=1-Q(579930,10**6)/16-Q(31700,10**6)/15-Q(30985,10**6)*2/31-Q(13106,10**6)*3/46-Q(1236,10**6)*5/77
    assert fp>Q(95,100)
    d=Q(48,100); v=Q(121,100); lam=Q(142,100)
    assert Q(209,1000)/fp<d*d
    # 0.6 ln(1.42) > .209 (positive Taylor series of 2 artanh)
    t=(lam-1)/(lam+1)
    assert Q(6,10)*2*(t+t**3/3)>Q(209,1000)
    assert lam*(1+d*d/(16-lam))<v*v
    assert (2+d)**2+v*v<8
    assert Q(867,1000)**2>Q(3,4)
    assert (4*Q(55,100)+d*Q(867,1000))**2+v*v*Q(3,4)<8
    for threshold,target in [(Q(55,100),0),(Q(84,100),-2)]:
        assert -4*threshold**2+d/2+v*(1-threshold**2)<target
    assert Q(836,1000)**2>1-Q(55,100)**2
    assert (4*Q(84,100)+d*Q(836,1000))**2+v*v*(1-Q(55,100)**2)<16
if __name__=='__main__':
    packet_controls()
    prof, pairs=run(48,1)
    assert prof=={(56,4,7,1,0):11,(56,5,8,1,0):10},prof
    print('PASS g=4 semisimple SCC, q32, all R>=48: aggregate j,w,z configurations',pairs)
    print('After scalar filters:',sorted(prof.items()),'Both signed packet classes impossible.')
    print('Hence S32<=2R for all R>=48. No assertion of exact scope for smaller R.')
