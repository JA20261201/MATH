"""Exact necessary scalar filter only; no matrix enumeration, no floating point.
d=4, g=3, q=32,33. See companion proof for all hypotheses and inequalities.
All profiles have R>=1 (the R=0 scaled projection is treated separately).
The integer upper witness L is the ACTUAL glue length; V is minimized, not guessed.
"""
from functools import cache
from math import isqrt
U=10**10

@cache
def loglower(P):
    # 10^6 ln P >= floor(log2(P^2048))*693147/2048. ln 2>693147/10^6.
    return 693147*((P**2048).bit_length()-1)//2048
@cache
def budget(w,P):
    # Upper bound in units of U obtained by lowering F(16), ln(P).
    return w*U-3*1323645*100000-4591*loglower(P)
@cache
def Gmax(R,r):
    # When rank A=3 all three positive Gram roots have total 48+R.
    if r==0:return (48+R)**3//27
    assert R<=16*r
    return 4096*R**r//r**r
@cache
def schur(R,m,a):return R**m>=4**a*m**m
@cache
def trace(R,p,m,v):
    if not m:return v==0
    T=min(p-14,isqrt(m*R))
    return (16*m+R+8*T)**m>=4**v*m**m

def run(q,w):
    before=after=zero=0
    for p in range(26,w+2):
      z=w+1-p
      for j in range(1,22):
        e=max(0,3+j-z);P0=(z+1)**2*16**e
        if P0>=65536:continue
        B0=budget(w,P0)
        for R in range(1,16*j):
          x=1+((q-32)*R//16);r=R+45-w
          if r<0 or 2*R+x>q*j:continue
          if 2*(1000*(2+p+max(j,z-3))+161*(18-p))>=1000*(96-x):continue
          G=Gmax(R,r)
          if P0>G or 2*(B0+(45-w)*U)<x*U:continue
          j2=max(0,(2*R+x-j+q-2)//(q-1))
          for c in range(min(z,r)+1):
            for L in range(max(2*e,3+j-c+e,2*(3-c)+j+j2),8):
              P=max(P0,(c+1)**2*4**L)
              if P>=65536 or P>G:break
              B=budget(w,P)
              if 2*(B+(45-w)*U)<x*U:break
              for m in ([r] if not c else range(min(r-c,R)+1)):
                if m>R:continue
                D=2*m+2*(w-45)+x
                D0=max(0,D+2*max(0,c-j))
                v=max(D0,D+6-L)
                a=2*(D0//q)+min(2,D0%q)
                if not m and (v or a):continue
                if 108*693147*a*100>B or not schur(R,m,a):continue
                if v*1000*U>2074*(m*U+B)-116*693147*a*100000:continue
                before+=1
                if not trace(R,p,m,v):continue
                after+=1
                zero+=m==0
                # Independently useful in the final pure-zero stratum.
                assert w==42 and m==0 and j in (2,3) and c==j+2 and L==1
                assert 6<=R<= (32 if q==32 else 15)
    print(q,w,'pre-trace, final, nil-only',before,after,zero,flush=True)
    return after
if __name__=='__main__':
 for q in (32,33):
  for w in range(41,53):
    result=run(q,w)
    assert result==({32:195,33:86}[q] if w==42 else 0)
