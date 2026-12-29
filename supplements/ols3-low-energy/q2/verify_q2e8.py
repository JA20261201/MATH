#!/usr/bin/env python3
"""Exact, external-package-free Q=2 E=8 proof certificate; tests both quartics."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import argparse
V=(
 ((-1,0,2,2),(1,-1,-1,2),(2,0,2,2)),
 ((2,2,2,0),(1,0,0,0),(0,1,0,0)),
 ((1,0,0,0),(-1,0,0,1),(2,0,0,0)),
 ((1,0,0,0),(0,1,1,1),(0,0,2,2)),
)
G=list(product(range(3),repeat=4))
S={12,19,21,36};m=31;n=62
assert G[m]==(1,0,1,1) and G[n]==(2,0,2,2)
def mult(a,b,f):
 z=[0]*7
 for i,v in enumerate(a):
  for j,w in enumerate(b):z[i+j]+=v*w
 for k in (6,5,4):
  for i,h in enumerate(f):z[k-4+i]+=z[k]*h
 return tuple(z[:4])
def rank(a):
 B=[list(map(Fraction,r)) for r in a];d=0
 for j in range(len(a[0])):
  i=next((i for i in range(d,len(a)) if B[i][j]),None)
  if i is None:continue
  B[d],B[i]=B[i],B[d]
  for i in range(d+1,len(a)):
   s=B[i][j]/B[d][j]
   B[i]=[a-s*c for a,c in zip(B[i],B[d])]
  d+=1
 return d
def checks(f,tag):
 rows=[]
 for k,p in enumerate(G):
  a,b,c,d=p;t=int((c,d)==((a+b)%3,(a+2*b)%3));r=int(k in S)+2*int(k==m)
  w=(1,0,0,0)
  for i,u in enumerate(p):w=mult(w,V[i][u],f)
  z=w[2]+w[3];x=z+2*int(k==n);bb,rem=divmod(x-2*t-r,4);assert rem==0
  # At one or two deletions only four entries of magnitude one remain.
  assert (x-2*(t-int(k==m))-int(k in S))%4==0
  assert (z-2*(t-int(k==m)-int(k==n))-int(k in S))%4==0
  rows.append([k,*p,t,int(k in S),r,z,x,bb])
 assert sum(q[7]**2 for q in rows)==8 and sum(q[6]**2 for q in rows)==4
 rk=[]
 for col in (8,9):
  out=[]
  for j in (1,2,3):
   B=[[0]*9 for _ in range(9)];h,k=[v for v in (1,2,3) if v!=j]
   for row in rows:
    y=row[1:5];B[3*y[0]+y[j]][3*y[h]+y[k]]=row[col]
   out.append(rank(B))
  rk.append(out)
 assert max(rk[0])==4 and max(rk[1])==5
 mx=max(abs(row[-1]) for row in rows)
 print(tag,'81 congruences; E(full)=8; E(punctures)=4; maximum |B|',mx,'rank profiles [quartic part, full]',rk)
 return rows
def csv(rows):
 labels='index a b c d T R4 R8 Z X B'.split()
 return '\n'.join(','.join(map(str,row)) for row in [labels]+rows)+'\n'
def conv(x,y):
 z=[0]*(len(x)+len(y)-1)
 for i,a in enumerate(x):
  for j,b in enumerate(y):z[i+j]+=a*b
 return z
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--write',action='store_true');a=p.parse_args()
 for name,f,q in [('split',[-1,2,1,2],[1,1,1]),('real',[3,-10,5,2],[-3,1,1])]:
  assert conv([1,-3,1],q)==[-v for v in f]+[1]
  rows=checks(f,name);fn=Path(__file__).with_name('81-'+name+'.csv')
  if a.write:fn.write_text(csv(rows))
  else:assert fn.read_text()==csv(rows)
