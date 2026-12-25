"""Additional necessary tests for double-null SCCs. No matrix enumeration."""
from fractions import Fraction as F
from functools import lru_cache
# Baseline is checked in the original script; read only its shared prefix.
from pathlib import Path
src=Path(__file__).resolve().parent/'double-null-envelope.py'
ns={}
exec(compile(src.read_text().split('def rows(q):')[0], str(src), 'exec'),ns)
f,b,L2,lower_log=(ns[s] for s in ('f','beta','l2','lower_log'))
GRID=1<<16
@lru_cache(None)
def scaled_root(m,a):
    lo,hi=GRID,16*GRID
    H=4**a*GRID**m
    while lo<hi:
        mid=(lo+hi+1)//2
        if mid**m<=H:lo=mid
        else:hi=mid-1
    return lo
@lru_cache(None)
def trace_ok(m,k,R,T):
    return k<=0 or (m>0 and (16*m)**m*4**k <= (16*m+R+8*T)**m)
@lru_cache(None)
def head_ok(m,a,R,r,P):
    J=r-m
    assert 0<m<=r
    h=scaled_root(m,a)
    v=R*GRID-m*h
    if v<0 or (J and v==0):return False
    if J and v<J*h:
        if P*GRID**r*J**J > 256*h**m*v**J:return False
    return True
def rows2(q):
    orig=passed=0; bands={}; countw={}; low={28:set(),29:set()};jmax=0
    for w in range(28,35):
      for p in range(18,w+2):
        z=w+1-p
        for j in range(1,14):
          P=(z+1)**2*16**max(0,2+j-z)
          B=w-2*f-b*lower_log(P)
          if B<0:continue
          for R in range(16*j):
            x=1+(q-32)*R//16;r=R+30-w;k=2*(w-30)+x;M=min(r,R);T=p-10
            if r<0 or 2*R+x>q*j or F(x,2)>B+30-w:continue
            if 32-F(x,2)<=1+p+F(161,1000)*(12-p)+max(j,z-2):continue
            if r and R<16*r and P*r**r>256*R**r:continue
            if not trace_ok(M,k,R,T):continue
            orig+=1
            accepted=False
            for m in range(M+1):
                if not trace_ok(m,k,R,T):continue
                D=max(0,2*m+k)
                a=2*(D//q)+min(2,D%q)
                if D>=2:a=max(2,a)
                if not m and D:continue
                if F(54,100)*2*a*L2>B:continue
                if F(2074,1000)*(m+B)-F(116,100)*L2*a<D:continue
                if m and not head_ok(m,a,R,r,P):continue
                accepted=True
                if w in low: low[w].add(m)
                else: break
            if accepted:
                passed+=1;bands.setdefault(w,set()).add(R);countw[w]=countw.get(w,0)+1;jmax=max(jmax,j)
    return q,orig,passed,jmax,{w:sorted(m) for w,m in low.items()},countw,{w:(min(s),max(s)) for w,s in bands.items()}
if __name__=='__main__':
    print(rows2(32),flush=True);print(rows2(33),flush=True)
