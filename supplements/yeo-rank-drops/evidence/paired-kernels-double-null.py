"""Recheck required packed strata, and independently test the cross-kernel identity."""
from pathlib import Path
from fractions import Fraction
import itertools, runpy, sympy as s
from sympy.matrices.normalforms import smith_normal_form
p=Path(__file__).resolve().parent
src=(p/'layer-packed-envelope.py').read_text().split("if __name__")[0]
# Instrument the previously published scalar predicate; keep every accepted low-w m.
src=src.replace("range(28,35)","range(28,30)").replace("accepted=True","raw[q].add((w,z,j,R,m)); accepted=True")
ns={'__file__':str(p/'layer-packed-envelope.py'),'raw':{32:set(),33:set()}};exec(compile(src,'layer-packed-envelope.py','exec'),ns)
assert 2*ns['f']+ns['b']*ns['lower_log'](28)>28
for q in (32,33):
 ns['rows2'](q); a=ns['raw'][q]
 assert {(z,j) for w,z,j,R,m in a if w==28}=={(3,1),(4,1),(4,2)}
 assert all(R>=2 and m<=1 for w,z,j,R,m in a if w==28)
 assert all(m==0 for w,z,j,R,m in a if w==29)
 # Count the surviving old low-w tuples removed; high-w triples were not rerun here.
 a={(w,z,j,R) for w,z,j,R,m in a}
 remove={row for row in a if row[0]==28 or row[2]==1}
 print('q',q,'newly excluded scalar tuples',len(remove),'by w:', {w:sum(r[0]==w for r in remove) for w in (28,29)})
# On all signed partial rank factorizations below we know the primitive kernels explicitly.
def embedding(S,signs,n):
 l=sorted(S);v=s.zeros(n,1)
 for i,a in zip(l,signs):v[i]=a
 U=s.Matrix.hstack(v,*[s.eye(n)[:,i] for i in range(n) if i not in S])
 K=s.zeros(n,len(S)-1)
 for j,i in enumerate(l[1:]):K[i,j]=signs[0];K[l[0],j]=-signs[j+1]
 return U,K
def rank2(M):
 a=[[int(M[i,j])%2 for j in range(M.cols)] for i in range(M.rows)]
 r=0
 for j in range(M.cols):
  pivot=next((i for i in range(r,M.rows) if a[i][j]),None)
  if pivot is None:continue
  a[pivot],a[r]=a[r],a[pivot]
  for i in range(r+1,M.rows):
   if a[i][j]:a[i]=[x^y for x,y in zip(a[i],a[r])]
  r+=1
 return r
tot=0
for sz in (2,3,4,5):
 for overlap in range(sz+1):
  n=2*sz-overlap;I=set(range(sz));J=set(range(sz-overlap,n))
  for sign in itertools.product((-1,1),repeat=sz-1):
   U,L=embedding(I,(1,)*sz,n); V,K=embedding(J,(1,*sign),n);h=U.cols
   D=s.eye(h)
   if h>1:D[0,h-1]=2
   D[0,0]=3 # odd, need not be one
   A=U*D*V.T; S=smith_normal_form(A+4*s.eye(n),domain=s.ZZ)
   W=L.T*K
   assert sum(int(S[i,i])%8==0 for i in range(n))==sz-1-rank2(W)
   assert A.rank()- (A*A).rank()==sz-1-W.rank()
   if overlap<sz:assert W.rank()==rank2(W)==overlap
   else:assert sz-1-rank2(W)==int(sz%2==0)
   tot+=1
print('actual integral matrix SNF / rational and mod-two kernel-pairing checks:',tot)
# Independent support enumeration for the minimal basis count (unimodular initial chart);
# equality of base count forces signed coordinates, so signs are irrelevant here.
for h in range(1,6):
 for z in range(1,6):
  for assn in itertools.product(range(h),repeat=z):
   bases=1
   for d in range(h):bases*=1+assn.count(d)
   assert (bases==z+1)==(len(set(assn))==1)
print('minimal parallel chart equality verified for rank/corank 1..5')
# Actual terminal-map examples with several equal-length nil chains, comparing finite Smith
# lower and squared volume upper exactly. These need not be counterexamples or strong blocks.
checks=0
for j in (1,2,3):
 for t in (1,2,3):
  for c in (1,2):
   N=s.zeros(t+1)
   for i in range(t):N[i,i+1]=c
   A=s.diag(-4,-4,*([N]*j))
   C=4*s.eye(A.rows)+A; T=C*A**t
   rank=T.rank(); assert rank==j
   D=smith_normal_form(T,domain=s.ZZ)
   ds=abs(s.prod([D[i,i] for i in range(j)]))
   def v2(n):
    n=abs(int(n));return (n&-n).bit_length()-1
   S0=smith_normal_form(C,domain=s.ZZ)
   vals=sorted([v2(S0[i,i]) for i in range(A.rows) if S0[i,i]],reverse=True)[:j]
   assert v2(ds)>=sum(vals)-2*t*j
   E=sum(i*i for i in A); R=E-32; J=j*t
   ys=(T.T*T).eigenvals();vol2=s.prod([v**a for v,a in ys.items() if v])
   assert vol2*J**J<=16**j*R**J
   checks+=1
print('multi-terminal volume and transfer exact matrix examples:',checks)
