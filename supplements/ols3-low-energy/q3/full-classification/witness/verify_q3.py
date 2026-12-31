#!/usr/bin/env python3
"""81 independent integer column reductions in Z[t]/(t^3-3t+1). No packages."""
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import argparse,csv
K = (1,0,0)
def mul(u,v):
    a=[0]*5
    for i,x in enumerate(u):
        for j,y in enumerate(v):a[i+j]+=x*y
    for d in (4,3):
        a[d-3]-=a[d];a[d-2]+=3*a[d]
    return tuple(a[:3])
def prod(xs,op,init):
    for v in xs:init=op(init,v)
    return init
m=(2,2,1,0)
rational=((1,7,-3),(1,0,12),(1,-3,1),(6,1,1))
cubic=((K,(2,8,-1),(-3,6,-3)),
       (K,(1,1,-1),(0,12,3)),
       (K,(3,-3,-3),(-1,1,1)),
       ((6,-6,3),K,(0,1,0)))
grid=list(product(range(3),repeat=4))
R={1:1,2:1,10:1,11:-1,17:-1,28:-1,29:-1,34:-1,37:1}
def flat(a,b,c,d):return ((a*3+b)*3+c)*3+d
assert flat(*m)==75
rows=[]
for j,z in enumerate(grid):
    a,b,c,d=z;t=int((c,d)==((a+b)%3,(a+2*b)%3));r=R.get(j,0)
    h=prod((cubic[i][s] for i,s in enumerate(z)),mul,K)
    p=prod((rational[i][s] for i,s in enumerate(z)),int.__mul__,1)
    val=3*int(z==m)+p-h[2]
    lift,rem=divmod(val-r-3*t,9);assert rem==0
    rows.append([j,*z,t,r,p,h[2],val,lift])
assert sum(q[6]**2 for q in rows)==9
assert sum(q[5] for q in rows)==9
assert all(q[9]==q[6]+3*q[5]+9*q[10] for q in rows)
def rank(mat):
    m=[list(map(F,r)) for r in mat];n=len(m);c=0
    for j in range(len(m[0])):
        i=next((i for i in range(c,n) if m[i][j]),None)
        if i is None:continue
        m[i],m[c]=m[c],m[i]
        for i in range(c+1,n):
            a=m[i][j]/m[c][j];m[i]=[v-a*w for v,w in zip(m[i],m[c])]
        c+=1
    return c
ranks=[]
for k in (1,2,3):
    q=[[0]*9 for _ in range(9)];h,l=[t for t in (1,2,3) if t!=k]
    for row in rows:
        z=row[1:5];q[3*z[0]+z[k]][3*z[h]+z[l]]=row[9]
    ranks.append(rank(q))
assert ranks==[5,5,5]
assert all( (t**3-3*t+1)*(u**3-3*u+1)<0 for t,u in [(-2,-1),(0,1),(1,2)])
assert max(abs(r[-1]) for r in rows)==288
header='index a b c d T R rational_product cubic_t2 X B'.split()
def table():return '\n'.join(','.join(map(str,r)) for r in [header]+rows)+'\n'
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write-csv',action='store_true');args=parser.parse_args()
    fn=Path(__file__).with_name('Q3-certificate-81.csv')
    if args.write_csv:fn.write_text(table())
    else:assert fn.read_text()==table()
    print('Rows 81, E(R) 9, max |B|',max(abs(r[-1]) for r in rows),'max |X|',max(abs(r[-2]) for r in rows),'three exact cut ranks',ranks)
    print('No external software; cubic has one real root in each of (-2,-1), (0,1), (1,2).')
