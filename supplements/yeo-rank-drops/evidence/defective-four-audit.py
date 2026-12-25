from fractions import Fraction as F
from math import isqrt
from functools import cache
from collections import Counter

def lnlo(n): return F(69314718*((n**64).bit_length()-1),64*10**8)
def lnhi(n): return F(69314719*((n**64).bit_length()),64*10**8)
def sqrtup(x):
    s=10**6
    return F(1+isqrt(x.numerator*s*s//x.denominator),s)
b=F(548958,10**6); f16=F(13184094164,10**9)
@cache
def cap(G):return b*lnlo(G)
@cache
def flag(R,r):
    if r==1:return F(R**2)
    n=r-1
    Y=4*sqrtup(F(R-16,n))+sqrtup(F(R*(R-16)))/n
    X=F(R,r)**r if 16*r<=R else 16*F(R-16,n)**n
    return R*Y**(2*n)*X
def run():
    leaves=[]
    for w in range(65,73):
      for z in range(w-32):
       p=w+1-z
       for j in range(1,31):
        if 2*(1000*(3+p+max(j,z-4))+161*(22-p))>=126000:continue
        e=max(0,4+j-z); P=(z+1)**2*16**e
        if 5*f16+cap(P)>w:continue
        for R in range(16,16*j):
            r=R+60-w
            if r<=0:continue
            j2=max(0,(2*R+2-j+30)//31)
            for c in range(z+1):
             L=max(0,2*e,4+j-c+e,2*(4-c)+j+j2)
             Q=max(P,(c+1)**2*4**L)
             B=w-5*f16-cap(Q)
             if B<0:continue
             u2=min(F(R-16),B/F(95,100))
             if u2*flag(R,r)>=4**(2*R+2):leaves.append((w,z,c,j,R))
    print('profiles',leaves)
    assert leaves==[(69,10,10,6,R) for R in range(88,96)]
def packet():
 # Seven-factor F(2), derivative at 16, with coarse certified lower logarithms used above.
 W=[548958,32597,48826,7381,1063,142,137]; polys=[(1,0),(1,-1),(2,-1),(3,-2),(5,-5,1),(7,-8,2),(11,-12,3)]
 def ev(p,x):
    z=0
    for a in p:z=z*x+a
    return z
 fp=1-sum(F(w*ev(tuple((len(p)-1-i)*a for i,a in enumerate(p[:-1])),16),10**6*ev(p,16)) for p,w in zip(polys,W))
 f2=1-sum(F(w,10**6)*lnhi(ev(p,2)) for p,w in zip(polys,W))
 assert 1-sum(F(w*ev(tuple((len(p)-1-i)*a for i,a in enumerate(p[:-1])),2),10**6*ev(p,2)) for p,w in zip(polys,W))>0
 # use higher resolution enclosure to prove near-sharp packet constants
 def loglow(n):return F(69314718*((n**1024).bit_length()-1),1024*10**8)
 B=69-5*f16-b*loglow(121)
 assert fp>F(95,100) and B<fp*F(47,100) and f2>B
 assert 5*f16+b*loglow(289)>69 # min height<17
 assert (22*((80+F(47,100)-22)/4)**4)<16**5
 # For ||N||^2+||Q||^2<.47:
 assert F(69,100)**2>F(47,100)
 assert 2*(1+F(47,100)/((4-F(69,100))**2-2))<F(146,100)**2
 assert F(8)*F(57,100)-4>(1-F(57,100)**2)*F(69,100)
 for lo,hi,t in [(F(0),F(53,100),F(1)),(F(53,100),F(60,100),F(85,100))]:
    assert 1-lo**2<=t*t
    v=sqrtup((F(57,100)*hi)**2+t**2)
    assert (4*hi+F(69,100)*v)**2+(F(146,100)*t)**2<11
 p=F(60,100)
 assert (-4+F(69,200))*p*p+F(69,200)+F(146,100)*(1-p*p)<0
 print('weighted packet rejected; all scalar comparisons passed')
if __name__=='__main__':run();packet()
