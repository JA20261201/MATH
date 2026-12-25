import itertools
from sympy import Matrix,ZZ,diag
from sympy.matrices.normalforms import smith_normal_form
def v2(i):
 i=abs(int(i));return (i&-i).bit_length()-1 if i else 100
def L(C,s,t):
 D=smith_normal_form(C,domain=ZZ);return sum(max(0,min(t,v2(D[j,j]))-s) for j in range(C.rows))
# triangular basis for primitive x=e1, C=[[0,r],[0,B]]: H intersect 2^kG membership via finite image modulo 2^k
def hmod(C,k):
 mod=2**k; M=C.row_join(mod*Matrix.eye(C.rows))
 d=abs(int(smith_normal_form(M,domain=ZZ).diagonal().applyfunc(abs).prod())) if False else None
 def idx(M):
  S=smith_normal_form(M,domain=ZZ)
  return abs(int(S[0,0]*S[1,1]*S[2,2]))
 return idx(M)//idx(M.row_join(Matrix([1,0,0])))
n=0
for u,v,a,b in itertools.product(range(-2,3),repeat=4):
 C=Matrix([[0,u,v],[0,a,b],[0,0,0]]); B=C[1:,1:]
 for s,t in [(0,2),(2,5),(2,34)]:
  assert 2**(L(C,s,t)-L(B,s,t)) == hmod(C,t)//hmod(C,s)
  n+=1
C=Matrix([[1,1,2],[0,0,2],[1,1,4]]);B=Matrix([[1,4],[1,4]])
assert C*Matrix([4,0,-1]) == 2*Matrix([1,-1,0])
assert sum(int(j)**2 for j in C-4*Matrix.eye(3))-sum(int(j)**2 for j in B-4*Matrix.eye(2))==10
print(n,'clipped-length identities; defective example, delta = 10, exact debit =',L(C,2,34)-L(B,2,34))
