"""Rational outer exhaustion of w=30..33. No matrix enumeration or floating point."""
from fractions import Fraction as Q
from functools import cache
from itertools import product

def series(x):
    z=(x-1)/(x+1)
    return 2*sum((z**(2*i+1)/(2*i+1) for i in range(10)),Q(0))
ln2=series(Q(2))
@cache
def lnlo(N):
    s=N.bit_length()-1
    return s*ln2+series(Q(N,2**s))
@cache
def orbit_budget(w,P):return w-2*Q(1323645,100000)-Q(4591,10000)*lnlo(P)
@cache
def gram_ok(P,r,R):return P*r**r<=256*R**r
@cache
def schur_ok(R,m,a):return R**m>=4**a*m**m

def run(q,w):
    survivors=[]
    before_joint=0
    for p in range(18,w+2):
      z=w+1-p
      for j in range(1,14):
        e0=max(0,2+j-z)
        P0=(z+1)**2*16**e0
        B0=orbit_budget(w,P0)
        if B0<0:continue
        for R in range(1,16*j):
          x=1+(q-32)*R//16
          r=R+30-w
          if r<=0 or 2*R+x>q*j or Q(x,2)>B0+30-w:continue
          if 32-Q(x,2)<=1+p+Q(161,1000)*(12-p)+max(j,z-2):continue
          if not gram_ok(P0,r,R):continue
          for m in range(1,min(r,R)+1):
            J=r-m
            D=2*m+2*(w-30)+x
            a=2*(D//q)+min(2,D%q)
            if D>=2:a=max(2,a)
            if Q(108,100)*a*ln2>B0 or not schur_ok(R,m,a):continue
            vmax=Q(2074,1000)*(m+B0)-Q(116,100)*ln2*a
            for V in range(D,1+int(vmax)):
              for c in range(0 if J==0 else 1,min(J,z)+1):
                before_joint+=1
                # From the mixed glue budget and the bordered cross-layer bound.
                Lmin=max(0,D+4-V,2+j-c+e0)
                P=max(P0,(c+1)**2*4**Lmin)
                if not gram_ok(P,r,R):continue
                B=orbit_budget(w,P)
                if Q(x,2)>B+30-w or Q(108,100)*a*ln2>B:continue
                if V>Q(2074,1000)*(m+B)-Q(116,100)*ln2*a:continue
                survivors.append((R,p,j,m,V,c,Lmin))
    print(q,w,"profiles before joint test",before_joint,"survivors",len(survivors),flush=True)
    assert not survivors

if __name__=='__main__':
    for q,w in product((32,33),range(30,34)):run(q,w)
