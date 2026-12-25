"""w=30 only: rational outer envelope; enumerate (R,p,j,m,V) necessary conditions."""
from fractions import Fraction as F
from functools import lru_cache
def series(x):
    z=(x-1)/(x+1)
    return 2*sum((z**(2*i+1)/(2*i+1) for i in range(10)),F(0))
l2=series(F(2))
@lru_cache(None)
def lnlo(N):
    s=N.bit_length()-1
    return s*l2+series(F(N,2**s))
def rows(q):
    pre=[]; post=[]
    for p in range(18,32):
      z=31-p
      for j in range(1,14):
        P0=(z+1)**2*16**max(0,2+j-z)
        if P0>=256:continue
        for R in range(1,16*j):
          x=1+(q-32)*R//16
          if 2*R+x>q*j:continue
          if 32-F(x,2)<=1+p+F(161,1000)*(12-p)+max(j,z-2):continue
          B0=30-2*F(1323645,100000)-F(4591,10000)*lnlo(P0)
          if x>2*B0:continue
          for m in range(1,R):
            J=R-m;D=2*m+x;a=2*(D//q)+min(2,D%q)
            vmax=F(2074,1000)*(m+B0)-F(116,100)*l2*a
            for V in range(D+2,1+int(vmax)):
              Lmin=max(0,D+4-V);P=max(P0,4**(Lmin+1))
              B=30-2*F(1323645,100000)-F(4591,10000)*lnlo(P)
              if x>2*B or F(108,100)*a*l2>B:continue
              if V>F(2074,1000)*(m+B)-F(116,100)*l2*a:continue
              if (16*m)**m*4**(V-2*m)>(16*m+R+8*(p-10))**m:continue
              candidate=(R,p,j,m,V,a)
              pre.append(candidate)
              if R**m>=4**a*m**m:post.append(candidate)
    return pre,post
if __name__=='__main__':
    for q in [32,33]:
        pre,post=rows(q)
        assert pre==[(14,28,1,13,30,2),(15,28,1,13,30,2),(15,28,1,14,32,2)] and not post
        print(f'q={q}: pre-Schur (R,p,j,m,V,a0): {pre}; post-Schur: {post}',flush=True)
