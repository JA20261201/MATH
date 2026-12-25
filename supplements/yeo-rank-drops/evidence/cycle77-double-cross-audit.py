"""Alternative integer check, enumerating the glue budget L; independent of source routines.
A lower bound for ln(P) follows using integer bit lengths (ordinary integer powers)
and ln(2)>693147/10^6 (e.g. first 7 atanh terms at 1/3).
The pre-trace/head checkpoint omits both bounds. For 30<=w<=34, r>0,
G <= 256(1+(w-30)/r)^r <=256*exp(4)<256*3^4<4^8. Thus L<=8 is safe.
"""
from functools import cache
from itertools import product
U=10**10
@cache
def ln6(p):return 693147*((p**2048).bit_length()-1)//2048
@cache
def b10(w,p):return w*U-2*1323645*(U//100000)-4591*ln6(p)
@cache
def gram_ok(p,R,r):return p*r**r<=256*R**r
@cache
def schur_ok(R,m,a):return R**m>=4**a*m**m
@cache
def hnum(m,a):
    scale=4096
    lo,hi=scale,16*scale
    while lo<hi:
        t=(lo+hi+1)//2
        if t**m>4**a*scale**m:hi=t-1
        else:lo=t
    return lo
@cache
def head_ok(R,r,m,a,P):
    h=hnum(m,a);j=r-m;v=4096*R-h*m
    if v<0 or j and not v:return False
    if j and v<h*j: return P*(4096**r)*j**j<=256*h**m*v**j
    return True
@cache
def trace_ok(v,m,R,p):return (16*m)**m*4**(v-2*m) <= (16*m+R+8*(p-10))**m
def run(q,w):
    before=set(); after=set()
    for j in range(1,14):
      for p in range(18,w+2):
        z=w+1-p; extra=max(0,2+j-z); low0=(z+1)**2*16**extra
        for R in range(1,16*j):
          x=1+((q-32)*R//16); r=R+30-w
          if r<=0 or 2*R+x>q*j:continue
          if 2*(1000*(1+p+max(j,z-2))+161*(12-p))>=1000*(64-x):continue
          for L in range(9):
            for c in range(0,min(z,r)+1):
              if L<2+j-c+extra:continue
              P=max(low0,4**L*(c+1)**2)
              B=b10(w,P)
              if 2*(B+(30-w)*U)<x*U or not gram_ok(P,R,r):continue
              for m in [r] if c==0 else range(1,r-c+1):
                D=2*m+2*(w-30)+x
                a=2*(D//q)+min(D%q,2)
                if 108*693147*a*100>B or not schur_ok(R,m,a):continue
                vmax=(2074*(m*U+B)-116*693147*a*100000)//(1000*U)
                # 1.16*(693147/10^6)*a; multiplied by 1000*U gives 116*693147*a*100000
                for v in range(max(D,D+4-L),vmax+1):
                    phases=(R,p,j,m,v,c,L,P,a)
                    before.add(phases)
                    if not trace_ok(v,m,R,p):continue
                    if not head_ok(R,r,m,a,P):continue
                    after.add(phases)
    print(q,w,'before trace/head',len(before),'after',len(after),sorted(after)[:4],flush=True)
    assert not after
if __name__=='__main__':
    for q,w in product([32,33],range(30,35)):run(q,w)
