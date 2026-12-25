"""Independent outer relaxation, entirely integer-scaled: no imports of production code.
Lower ln(P) via bit_length(P**2048)-1 and rational ln2 lower bound.
Loops enumerate V via atomized L choices, rather than computing it from Lmin;
omit the R/trace test intentionally. No matrix enumeration/Lean claim.
"""
from functools import cache
from fractions import Fraction as Q
@cache
def budget(P):
    lower_log2=Q((P**2048).bit_length()-1,2048)
    return 30-2*Q(1323645,100000)-Q(4591,10000)*Q(6931,10000)*lower_log2
def run(q):
    prefix=set(); final=set()
    for j in range(1,14):
      for z in range(14):
        p=31-z
        min_gram=(z+1)**2*16**max(0,j+2-z)
        for r in range(1,16*j):
          x=1+((q-32)*r//16)
          if 2*r+x>q*j:continue
          if 2*(1000*(1+p+max(j,z-2))+161*(12-p))>=1000*(64-x):continue
          for L in [0,1,2]:
            low=max(min_gram,4**(L+1))
            if low>=256:continue
            b=budget(low)
            if 2*b<x:continue
            for m in range(1,r):
              d=2*m+x; a=min(d%q,2)+2*(d//q)
              if Q(108*6931,100*10000)*a>b:continue
              high=int(Q(2074,1000)*(m+b)-Q(116*6931,100*10000)*a)
              for v in range(d+4-L,high+1):
                prefix.add((r,p,j,m,v,a))
                if r**m>=m**m*4**a:final.add((r,p,j,m,v,a))
    print(q,'before residual Schur',len(prefix),sorted(prefix),'after',sorted(final))
    assert not final
for q in [32,33]:run(q)
