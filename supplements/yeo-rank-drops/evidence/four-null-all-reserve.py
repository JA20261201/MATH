from math import isqrt
from functools import lru_cache
from collections import Counter
from sys import argv
U=10**10
@lru_cache(None)
def loglo(n):
    return 693147*((n**128).bit_length()-1)//128
@lru_cache(None)
def bcap(w,P):
    return w*U-4*1323645*100000-4591*loglo(P)
@lru_cache(None)
def traceok(R,p,m,v):
    return m==0 and not v or m>0 and (16*m+R+8*min(p-18,isqrt(m*R)))**m>=4**v*m**m
@lru_cache(None)
def schurok(R,m,a):
    return R**m>=4**a*m**m
def run(Rmin,x=2):
  prof=Counter(); Rmaxall=0
  for j in range(1,31):
    Rhi=(32*j-x)//2
    if Rhi<Rmin:continue
    for w in range(54,73):
      for z in range(w-32):
        p=w+1-z
        if 2*(1000*(3+p+max(j,z-4))+161*(22-p)) >= 1000*(128-x): continue
        e=max(0,4+j-z)
        P0=(z+1)**2*16**e
        if P0>=2**20 or 2*(bcap(w,P0)+(60-w)*U)<x*U: continue
        rhi=Rhi+60-w; Ghi=65536*Rhi**rhi//rhi**rhi
        j2=max(0,(2*Rmin+x-j+30)//31)
        for c in range(min(z,rhi)+1):
          for L in range(max(0,2*e,4+j-c+e,2*(4-c)+j+j2),10):
            P=max(P0,(c+1)**2*4**L)
            if P>=2**20 or P>Ghi or (w==55 and P>=64) or (w==56 and P>=400):break
            B=bcap(w,P)
            if 2*(B+(60-w)*U)<x*U:break
            for m in range(max(0,Rmin+60-w) if not c else 0, min(rhi-c,Rhi)+1):
              D=2*m+2*(w-60)+x; D0=max(0,D+2*max(0,c-j))
              v=max(D0,D+8-L); a=2*(D0//32)+min(2,D0%32)
              if not m and (v or a):continue
              if 108*693147*a*100>B or not schurok(Rhi,m,a):continue
              if v*1000*U>2074*m*U+2000*B-116*693147*a*100000:continue
              if not traceok(Rhi,p,m,v):continue
              prof[(w,j,c,L,m)]+=1; Rmaxall=max(Rhi,Rmaxall)
    print('done j',j,'open',sum(prof.values()),flush=True)
  print('Rmax',Rmaxall, 'survivors',len(prof),'sample',prof.most_common(20))
  assert not prof, prof
if __name__=='__main__':run(48,2)
