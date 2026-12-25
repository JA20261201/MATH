#!/usr/bin/env python3
"""Finite exact regression for the pure glue–Gram transfer; not a proof."""
from random import Random
from math import prod
from collections import Counter
from sympy import Matrix,ZZ,eye,zeros
from sympy.matrices.normalforms import smith_normal_decomp
rng=Random(760825); count=Counter(); actual={}; nonunitglue=0

def sdecomp(M):
 d,u,v=smith_normal_decomp(M,domain=ZZ); vals=[abs(int(t)) for t in d.diagonal() if t]; k=len(vals)
 return vals,u[k:,:].T,v[:,k:]
def v2(x):return (x&-x).bit_length()-1
for b in (1,2,3):
 for g in (1,2,3,4):
  for jcase in range(5):
   d=2**b; nil=3+(jcase%2); n=g+nil;N=zeros(nil)
   N[0,1]=1+jcase%3
   if jcase%3==0:N[1,2]=2
   if nil>3 and jcase%3==1:N[2,3]=1
   # Start with an upper coupling that allows nontrivial primitive-image index.
   B=Matrix(g,nil,[rng.randrange(-2,3) for _ in range(g*nil)])
   A=(-d*eye(g)).row_join(B).col_join(zeros(nil,g).row_join(N))
   for attempt in range(35*n):
    if attempt>=n and all(any(A.row(i)) and any(A.col(i)) for i in range(n)):break
    i,j=rng.sample(range(n),2);h=rng.choice([-1,1]);A[i,:]=A[i,:]+h*A[j,:]; A[:,j]=A[:,j]-h*A[:,i]
   assert all(any(A.row(i)) and any(A.col(i)) for i in range(n))
   a,Z,W=sdecomp(A); e,KL,KR=sdecomp(A+d*eye(n)); I=abs(int((KL.T*KR).det()))
   assert len(e)==nil and prod(e)*I==d**nil; nonunitglue+=I>1
   pairing,q1,q2=sdecomp(Z.T*W); D=prod(pairing);c=q1.cols;J=len(a)-g
   assert c>=1 and J==N.rank()
   coef=(A.T*A).charpoly().all_coeffs();G=abs(int(coef[len(a)]))
   Bv=sum(min(b,v2(x)) for x in a);Lbit=Bv+v2(D);SO=sum(max(0,v2(x)-b) for x in e)
   assert SO<=b*J-b*g+Lbit, (b,g,jcase)
   assert G>=(2**Lbit*(c+1))**2,(b,g,jcase)
   count[b,g]+=1; actual[(c,v2(I))]=1
print('60 deterministic integral cases; b=1,2,3, g=1,2,3,4; all no zero row/column')
print('cases with nontrivial integral glue',nonunitglue,'distinct (radical rank,glue valuation) pairs',len(actual))
print('integer cap and Gram bounds: PASS')
# Unlike the pure family the glue may have odd prime factors; exercise exactly
# its 2-primary part and the separate determinant term at the nonzero roots.
oddI=0;mixed=0
for b in (1,2,3):
 for g in (1,2,3):
  for lam in (1,2,3,4):
   d=1<<b; m=1;nil=3+lam%2;n=g+m+nil;N=zeros(nil);N[0,1]=1+lam%3
   if lam%3==0:N[1,2]=1
   if nil>3:N[2,3]=1
   H=N.row_join(Matrix(nil,1,[rng.randrange(-2,3) for _ in range(nil)])).col_join(zeros(1,nil).row_join(Matrix([[lam]])))
   U=Matrix(g,m+nil,[rng.randrange(-2,3) for _ in range(g*(m+nil))]);A=(-d*eye(g)).row_join(U).col_join(zeros(m+nil,g).row_join(H))
   for attempt in range(35*n):
    if attempt>=n and all(any(A.row(i)) and any(A.col(i)) for i in range(n)):break
    i,j=rng.sample(range(n),2);h=rng.choice([-1,1]);A[i,:]=A[i,:]+h*A[j,:]; A[:,j]=A[:,j]-h*A[:,i]
   assert all(any(A.row(i)) and any(A.col(i)) for i in range(n))
   a,Z,W=sdecomp(A); e,KL,KR=sdecomp(A+d*eye(n));I=abs(int((KL.T*KR).det()))
   assert I*prod(e)==d**nil*(d+lam);oddI+=I!=(1<<v2(I)); cgr,rl,rr=sdecomp(Z.T*W);D=prod(cgr);c=rr.cols
   J0=N.rank();assert len(a)-g==m+J0 and c>=1
   G=abs(int((A.T*A).charpoly().all_coeffs()[len(a)]));Bv=sum(min(b,v2(x)) for x in a);Lb=Bv+v2(D);u=v2(d+lam);tot=sum(max(0,v2(x)-b) for x in e)
   assert tot==b*J0+u+b*g-v2(I)-Bv and tot<=b*J0+u-b*g+Lb
   assert G>=(2**Lb*(c+1))**2;mixed+=1
assert oddI>0
print('mixed residual: exact determinant identity, capped excess and Gram inequalities: PASS;',mixed,'instances;',oddI,'glue indices with odd prime divisor')
