from functools import cache
from math import isqrt
from collections import Counter
U=10**10
@cache
def loglower(P):return 693147*((P**2048).bit_length()-1)//2048
@cache
def budget(w,P):return w*U-4*1323645*100000-4591*loglower(P)
@cache
def Gmax(R,r):
    if r==0:return (64+R)**4//256
    if R>16*r:return (64+R)**(r+4)//(r+4)**(r+4)
    return 65536*R**r//r**r
@cache
def schur(R,m,a):return R**m>=4**a*m**m
@cache
def trace(R,p,m,v):
    if not m:return v==0
    T=min(p-18,isqrt(m*R))
    return (16*m+R+8*T)**m>=4**v*m**m
def run(x,jmax):
    cs=Counter(); rows=[]
    for w in range(54,112):
      for p in range(34,w+2):
        z=w+1-p
        for j in range(1,jmax+1):
          e=max(0,4+j-z); P0=(z+1)**2*16**e
          if P0>=2**20:continue
          B0=budget(w,P0)
          if 2*(B0+(60-w)*U)<x*U:continue
          if 2*(1000*(3+p+max(j,z-4))+161*(22-p))>=1000*(128-x):continue
          for R in range(1,min(47,16*j-1)+1):
            r=R+60-w
            if r<0 or 2*R+x>32*j:continue
            G=Gmax(R,r)
            if P0>G:continue
            j2=max(0,(2*R+x-j+30)//31)
            for c in range(min(z,r)+1):
              for L in range(max(0,2*e,4+j-c+e,2*(4-c)+j+j2),30):
                P=max(P0,(c+1)**2*4**L)
                if P>=2**20 or P>G or (w==55 and P>=64) or (w==56 and P>=400):break
                B=budget(w,P)
                if 2*(B+(60-w)*U)<x*U:break
                for m in ([r] if not c else range(min(r-c,R)+1)):
                  if m>R:continue
                  D=2*m+2*(w-60)+x
                  D0=max(0,D+2*max(0,c-j))
                  v=max(D0,D+8-L)
                  a=2*(D0//32)+min(2,D0%32)
                  if not m and (v or a):continue
                  if 108*693147*a*100>B or not schur(R,m,a):continue
                  if v*1000*U>2074*m*U+2000*B-116*693147*a*100000:continue
                  if not trace(R,p,m,v):continue
                  cs['old']+=1
                  if (w==55 and z==c==6):
                      assert j==2 and m==0 and L==0
                      cs['packet']+=1
                      continue
                  if w==55 and j==1 and c==5 and m==0:
                      assert L==0 and z in (5,6) and R>=4 and r==R+5
                      cs['terminal']+=1
                      continue
                  if m==1 and v>=3 and R==16:
                      assert r>m
                      cs['linear']+=1
                      continue
                  cs[(w,j,m,L,z,c)] +=1
                  rows.append((w,p,z,j,R,r,c,L,m,v,a,P))
    print(x,jmax,'old',cs.pop('old',0),'remaining',len(rows),flush=True)
    print(cs,flush=True)
    return rows
if __name__=='__main__':
    rows=run(2,30)
    assert not rows, rows
    print('PASS all-j x=2 local exclusion')
