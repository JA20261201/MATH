"""Select exact rank-41 minors and certify leading coefficients with rational elimination."""
from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
import random,sys,json
grid=list(product(range(3),repeat=4)); atoms={i:1 for i,(a,b,c,d) in enumerate(grid) if (c,d)==((a+b)%3,(a+2*b)%3)}
def pencil(x,om):
 out=[[0]*81 for i in range(54)];axes=[h for h in range(4) if h!=om]
 for p,c in x.items():
  t=grid[p];z=[t[j] for j in axes]
  for h in range(3):
   l=z[h]
   for j in range(3):
    col=27*h + 9*j + 3*t[om]+l;z[h]=j;row=9*z[0]+3*z[1]+z[2]
    if h<2:out[27*h+row][col]+=c
    if h>0:out[27*(h-1)+row][col]-=c
   z[h]=l
 return out
def get(A,L,rr,cc):
 rows=rr[:]; cols=cc[:];a=[[F(A[i][j]) for j in cc] for i in rr]
 b=[[F(L[i][j]) for j in cc] for i in rr];w=F(1);s=0
 for r in range(41):
  ij=next(((i,j) for i in range(r,len(a)) for j in range(r,len(cc)) if a[i][j]),None)
  if ij is None:break
  i,j=ij;a[r],a[i]=a[i],a[r];b[r],b[i]=b[i],b[r];rows[r],rows[i]=rows[i],rows[r]
  if j!=r:
   for h in range(r,len(a)):
    a[h][r],a[h][j]=a[h][j],a[h][r];b[h][r],b[h][j]=b[h][j],b[h][r]
   cols[j],cols[r]=cols[r],cols[j]
  k=a[r][r];w*=k
  for i in range(r+1,len(a)):
   if a[i][r]:
    f=a[i][r]/k
    for h in range(r,len(cc)):a[i][h]-=f*a[r][h];b[i][h]-=f*b[r][h]
  for j in range(r+1,len(cc)):
   if a[r][j]:
    f=a[r][j]/k
    for i in range(r+1,len(a)):b[i][j]-=f*b[i][r]
    a[r][j]=0
  s+=1
 for r in range(s,41):
  ij=next(((i,j) for i in range(r,len(a)) for j in range(r,len(cc)) if b[i][j]),None)
  if ij is None:return None
  i,j=ij;b[r],b[i]=b[i],b[r];rows[r],rows[i]=rows[i],rows[r]
  if j!=r:
   for h in range(r,len(a)):b[h][r],b[h][j]=b[h][j],b[h][r]
   cols[j],cols[r]=cols[r],cols[j]
  k=b[r][r];w*=k
  for i in range(r+1,len(a)):
   if b[i][r]:
    f=b[i][r]/k
    for h in range(r,len(cc)):b[i][h]-=f*b[r][h]
 assert w.denominator==1
 return dict(s=s,a=w.numerator,I=rows[:41],J=cols[:41])
def main():
 rng=random.Random(427)
 data=[]
 for i,line in enumerate(Path('ternary_high_unresolved.txt').read_text().splitlines()):
  row=list(map(int,line.split()))[1:];x=dict(zip(row[::2],row[1::2]));g=0;ann=[]
  pairs=[(pencil(x,h),pencil(atoms,h)) for h in range(4)]
  for rnd in range(10):
   for h,(A,L) in enumerate(pairs):
    rr=list(range(54));cc=list(range(81))
    if rnd:rng.shuffle(rr);rng.shuffle(cc)
    t=get(A,L,rr,cc)
    if not t:continue
    gg=gcd(g,abs(t['a']))
    if gg!=g: ann.append(dict(h=h,**t));g=gg
    if g<5:break
   if g and g<5:break
  print(i+1,g,[(t['h'],t['s'],t['a']) for t in ann],flush=True)
  data.append(dict(R=x,gcd=g,cert=ann))
 Path('nine_minors.json').write_text(json.dumps(data,separators=(',',':')))
if __name__=='__main__':main()
