"""Independent small finite sanity pass for stronger individual-cut modulus."""
from pathlib import Path
import sys
from itertools import product
def gen(A,mod):
 n=len(A);A=[r[:] for r in A]
 for k in range(n):
  chosen=min(((A[i][j]&-A[i][j],i,j) for i in range(k,n) for j in range(k,n) if A[i][j]),default=None)
  if chosen is None:return k
  g,i,j=chosen
  A[k],A[i]=A[i],A[k]
  for row in A:row[k],row[j]=row[j],row[k]
  h=pow(A[k][k]//g,-1,mod)
  for i in range(k+1,n):
   c=A[i][k]//g*h
   for j in range(k+1,n):A[i][j]=(A[i][j]-c*A[k][j])%mod
 return n
def check(forms,mod):
 ans=[]
 for d in range(2,mod//2,4):
  table=[]
  dd=2 if d%16 in (2,14) else 6
  for label,e,support in forms:
   if label!=dd:continue
   for signs in product((-1,1),repeat=len(support)):
    A=[[d*int(i==j) for j in range(9)] for i in range(9)]
    for p,s in zip(support,signs):
      i,j,w=p//18,p//2%9,p%2+1
      A[i][j]=(A[i][j]+s*w)%mod
    if gen(A,mod)<=6:
      table.append(e);break
  ans.append((d,sorted(table)))
 return ans
if __name__=='__main__':
 forms=[]
 for line in Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'recovery-mixed'/'exact'/'forms.txt').read_text().splitlines():
  _,d,e,*r=line.split();forms.append((int(d),int(e),list(map(int,r))))
 for mod in (16,32):
    hits=check(forms,mod); print(mod,hits)
    if mod==16: assert hits==[(2,[10]+[11]*12),(6,[11])]
    else: assert hits==[(d,[]) for d in (2,6,10,14)]
