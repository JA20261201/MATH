from math import isqrt
from fractions import Fraction as Q
def ubroot(M,D):
 return Q(isqrt(M*10**12//D)+1,10**6)
# Defective codimension-one volume flag; all rational upper bounds.
for R,H,s in [(61,4,4),(62,4,4),(63,4,4),(46,3,5),(47,3,5)]:
 vals=[]; D=R-16
 for r in range(1,R+2*s-13):
  zsq=R*D
  flag=zsq if r==1 else zsq*(4*ubroot(D,r-1)+ubroot(R*D,1)/(r-1))**(2*(r-1))
  q=Q(R,r)**r if R>=16*r else 16*Q(R-16,r-1)**(r-1)
  vals.append(flag*q)
 v=max(vals);bits=0
 while (1<<bits)<=v:bits+=1
 print(R,H,s,'rmax',len(vals),'max',vals.index(v)+1,'upper',bits,'target',64*H,'pass',v<(1<<(64*H)))
