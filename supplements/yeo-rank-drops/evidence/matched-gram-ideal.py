"""Exact finite controls, not the analytic proof. Run with Python3 and SymPy."""
from fractions import Fraction as Q
from itertools import permutations, product
from sympy import Matrix, diag, eye, ones, kronecker_product, ZZ, Symbol
from sympy.matrices.normalforms import smith_normal_form as smith

def energy(A):
    return sum(i*i for i in A)
def null(A):
    return A.cols-A.rank()
def mass(A,b,q):
    Z=smith(A,domain=ZZ)
    def v(x):
        if not x: return q+b
        y=abs(int(x)); return (y & -y).bit_length()-1
    return sum(max(0,min(q,v(x)-b)) for x in Z.diagonal())
def smallest(D,d):
    return energy(D)+D.rows*d*d-2*d*max(sum(abs(D[i,j]) for i,j in enumerate(p)) for p in permutations(range(D.rows)))
def gram_mult(A,D):
    return null(A.T*A-D*eye(A.cols))
def reducing(A,d):
    C=A+d*eye(A.rows)
    return all(C.T*k==0*k for k in C.nullspace())
def defect(A,d):
    C=A+d*eye(A.rows)
    return null(C**A.rows)-null(C)

h=Matrix([[1,1],[1,-1]])
H=kronecker_product(h,h)
K=kronecker_product(h,H)
for b in [2,3,4,5,6]:
    d=2**b; q=b*d*d
    # Defective -d, unrelated +d's paying, dense SCC after orthogonal mixing.
    B=diag(-d,-d,d,d); B[0,1]=d; A=H*B*H.T/4
    assert all(x.is_Integer for x in A) and len(A.strongly_connected_components())==1
    assert defect(A,d)==1 and gram_mult(A,d*d)==2 and not reducing(A,d)
    assert mass(A+d*eye(4),b,q)<=b*energy(A)
    # True g=2; neither reducing true kernel nor Gram-invariant generalized zero.
    B=diag(-d,-d,0,0,d,d,0,0);B[0,2]=2*d;B[1,6]=2*d;B[6,7]=2*d
    A=K*B*K.T/8; C=A+d*eye(8)
    assert all(x.is_Integer for x in A) and len(A.strongly_connected_components())==1
    assert null(C)==2 and defect(A,d)==0 and gram_mult(A,d*d)==2 and not reducing(A,d)
    assert any(A**8*A.T*A*v!=0*v for v in (A**8).nullspace())
    assert mass(C,b,q)<=b*energy(A)
    # Nonmatching positive integer packet: no exact D root anywhere.
    B[4,4]=B[5,5]=0; A=K*B*K.T/8; C=A+d*eye(8)
    assert all(x.is_Integer for x in A) and len(A.strongly_connected_components())==1
    assert not reducing(A,d) and null(C)==2 and defect(A,d)==0 and gram_mult(A,d*d)==0
    assert gram_mult(A,5*d*d)==2 and gram_mult(A,4*d*d)==1 and mass(C,b,q)<=b*energy(A)
    # Reducing g=2 with nonnormal complement; equality witness for k=2.
    X=Matrix([[0,1],[0,0]]); A=diag(-d,-d,X)
    assert reducing(A,d) and A*A.T!=A.T*A and mass(A+d*eye(4),b,q)<=b*energy(A)
    A=diag(-d,-d,0,0); assert mass(A+d*eye(4),b,q)==b*energy(A)

# Oblique deletion genuinely needed: left and right coordinate supports are disjoint.
C=ones(6)
for j in range(3): C[j+3,j]+=4
A=C-4*eye(6)
left={i for v in C.T.nullspace() for i in range(6) if v[i]}
right={i for v in C.nullspace() for i in range(6) if v[i]}
assert left=={0,1,2} and right=={3,4,5} and null(C)==2
M=C.minor_submatrix(0,3)
assert null(M)==1 and energy(A)-smallest(M,4)>=16
assert energy(A.row(0))+energy(A.col(3))-A[0,3]**2+8*abs(A[3,0])>=32
for q in range(1,40): assert mass(C,2,q)<=q+mass(M,2,q)
# Elementary coefficient changes. Remaining analytic inputs in cited exact scripts.
assert 17<Q(33,8)**2
assert Q(21125,20992)<Q(101,100) and Q(101,100)*Q(2601,3600)<Q(37,40)
assert Q(1,24)<Q(4,45) and Q(1,12)<Q(4,45) and 2<Q(29,20)**2
print('PASS: 5 dyadic bases; defective, doubly singular and strictly-above-D packet controls; reducing/equality controls; disjoint oblique deletion with 39 caps; exact numerical-range coefficients.')
