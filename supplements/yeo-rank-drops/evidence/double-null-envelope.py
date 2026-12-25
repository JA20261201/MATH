"""Outer integer-parameter box, not a search over matrices; exact rational arithmetic."""
from fractions import Fraction as F
from functools import lru_cache
def series(y):
    t=(y-1)/(y+1)
    return 2*sum((t**(2*k+1)/(2*k+1) for k in range(10)),F(0))
l2=series(F(2))
@lru_cache(None)
def lower_log(P):
    k=P.bit_length()-1
    return k*l2+series(F(P,2**k))
f=F(1323645,100000); beta=F(4591,10000)
assert 5**1000<4**1161
assert 2*(15-f)-2*beta*lower_log(7)<2
assert (15-f)-beta*(lower_log(9)-2*F(7,10))<F(3,2) # ln(9/4)> lower_ln9 - 2*.7
assert (15-f)-beta*lower_log(16)<F(1,2)
def rows(q):
    total=0; ww={}; jr=set()
    for w in range(28,35):
      for p in range(18,w+2):
        z=w+1-p
        for j in range(1,14):
          P=(z+1)**2*16**max(0,2+j-z)
          loglower=lower_log(P)
          if w < 2*f+beta*loglower: continue
          for R in range(32*j//2+1):   # q32, also q33: S>qR/16 and S<=qj imply R<16j
            if R>=16*j:continue
            x=1+(q-32)*R//16
            r=R+30-w
            if r<0 or 2*R+x>q*j:continue
            if F(x,2)>2*(15-f)-beta*loglower:continue
            # Strict: alpha<.161 while p>=18; 31.5 max.
            if 32-F(x,2)<=1+p+F(161,1000)*(12-p)+max(j,z-2):continue
            if r and R<16*r and P*r**r>256*R**r:continue
            k=2*(w-30)+x
            if k>0:
                m=min(r,R)
                if not m:continue
                lhs=(16*m)**m * 2**(2*k)
                rhs=(16*m+R+8*(p-10))**m
                if lhs>rhs:continue
            total+=1; ww.setdefault(w,set()).add(R);jr.add(j)
    return total, max(jr), {w:(min(s),max(s)) for w,s in ww.items()}
res32=rows(32);res33=rows(33)
assert res32==(16447,13,{28:(2,31),29:(1,95),30:(1,175),31:(4,191),32:(10,207),33:(26,159),34:(75,79)})
assert res33==(4440,12,{28:(2,31),29:(1,47),30:(1,47),31:(4,47),32:(10,47)})
print('q32 (integer tuple count, max j, R-band per w):',res32)
print('q33 (integer tuple count, max j, R-band per w):',res33)
