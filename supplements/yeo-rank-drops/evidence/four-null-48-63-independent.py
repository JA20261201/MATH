"""Fixed-nullity-four local slack, independent R-first exact replay."""
from functools import cache
from math import isqrt
from collections import Counter
U=10**10
@cache
def budget(w,P):
    lnlo=693147*((P**32).bit_length()-1)//32
    return w*U-4*1323645*100000-4591*lnlo
@cache
def gram(R,r):
    if r==0:return (64+R)**4//256
    if R>16*r:return (64+R)**(r+4)//(r+4)**(r+4)
    return 65536*R**r//r**r
@cache
def powR(R,m):return R**m
@cache
def powM(m):return m**m
def check(R):
    counts=Counter()
    for j in range((2*R+2+31)//32,31):
      for w in range(54,61+R):
        r=R+60-w
        G=gram(R,r)
        for p in range(34,w+2):
          z=w+1-p
          if 2*(1000*(3+p+max(j,z-4))+161*(22-p))>=126000:continue
          e=max(0,4+j-z)
          P0=(z+1)**2*16**e
          if P0>G or P0>=2**20:continue
          if 2*(budget(w,P0)+(60-w)*U)<2*U:continue
          j2=(2*R+2-j+30)//31
          for c in range(min(z,r)+1):
            for L in range(max(0,2*e,4+j-c+e,2*(4-c)+j+j2),30):
              P=max(P0,(c+1)**2*4**L)
              if P>G or P>=2**20:break
              if w==55 and P>=64 or w==56 and P>=400:break
              B=budget(w,P)
              if 2*(B+(60-w)*U)<2*U:break
              counts['glue']+=1
              for m in ([r] if c==0 else range(min(r-c,R)+1)):
                if m>R:continue
                D=2*m+2*(w-60)+2;D0=max(0,D+2*max(0,c-j))
                v=max(D0,D+8-L);a=2*(D0//32)+min(2,D0%32)
                if m==0 and (a or v):continue
                if 108*693147*a*100>B:continue
                if powR(R,m)<4**a*powM(m):continue
                if 1000*U*v>2074*m*U+2000*B-116*693147*a*100000:continue
                if m and (16*m+R+8*min(p-18,isqrt(m*R)))**m <4**v*powM(m):continue
                raise AssertionError((R,w,p,j,c,L,m,v,a,P))
    print(R,counts['glue'],0,flush=True)
for R in range(48,64):check(R)
print('PASS 16 reserves, all necessary profiles rejected')
