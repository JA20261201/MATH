from sympy import Matrix, Rational, eye, zeros, ilcm, Symbol
from functools import reduce
for r in range(2,8):
 D=r+1
 d=[Rational((-1)**j*(j+2),j+3) for j in range(D)]
 V=Matrix(D,D,lambda i,j:(-j)**i)
 shift=zeros(D)
 for i in range(r): shift[i+1,i]=1
 N=V.inv()*shift*V
 L=Matrix(D,D,lambda i,j: (-1)**(r+1)/d[0] if i+j==r else 0)
 H=V.T*L*V; G0=H.inv()
 Pi=[(eye(D)+j*N).inv() for j in range(D)]
 mats=[d[j]/d[0]*p*G0 for j,p in enumerate(Pi)]+[d[j]/d[0]*p*N*G0 for j,p in enumerate(Pi)]
 M=reduce(ilcm,[v.q for A in mats for v in A],1)
 for q in (r+1,2*r,3*r+2):
  Q=2**q;s=2**((q+r-1)//r);b=s**r//Q
  G=b*M**r*(eye(D)+M*s*N)*G0
  p=eye(D)[:,0]; w=p.T*G.inv()
  P=eye(D)-p*w/w[0]
  NP=P*N
  assert NP.charpoly().as_expr().expand()==(lambda z:z*sum(Rational(-1,M*s)**i*z**(r-i) for i in range(r+1)))(NP.charpoly().gen).expand()
  for j in range(D):
   B=d[j]/d[0]*Pi[j]*G
   assert B==B.T and all(v.q==1 for v in B)
   e=eye(D)[:,j];lam=-Q*(d[j]/d[0])/w[j]
   A=Q*B+lam*e*e.T
   assert A==d[j]/d[0]*(eye(D)+j*NP).inv()*(Q*P*G)
   assert A.rank()==r and A*w.T==zeros(D,1)
  m=M*s
  assert all(w[j]==-Q/d[0]*sum(Rational(j,m)**i for i in range(r+1)) for j in range(D))
 print(f"PASS r={r}, three precisions, exact rational Gram, compression, characteristic polynomial, ranks")
