"""Exact instances of the general lattice identities, not an exhaustive search."""
from itertools import product
from math import prod
from sympy import Matrix, eye, zeros, diag, ZZ
from sympy.polys.matrices import DomainMatrix
from sympy.polys.matrices.normalforms import smith_normal_decomp
from sympy.matrices.normalforms import smith_normal_form

def smith(T):
    d, u, v = smith_normal_decomp(DomainMatrix.from_Matrix(T).convert_to(ZZ))
    d,u,v = [a.to_Matrix() for a in (d,u,v)]
    r = sum(bool(d[i,i]) for i in range(min(T.shape)))
    return [abs(int(d[i,i])) for i in range(r)],u[r:,:].T,v[:,r:]

def index(T):
    d = smith_normal_form(T,domain=ZZ)
    return abs(prod(int(d[i,i]) for i in range(min(T.shape)) if d[i,i]))

def val(x):
    return (x & -x).bit_length()-1

def height(T):
    return int((T.T*T).det())

count=0
subgroups=set()
for a,b,c,d,e in product(range(2),repeat=5):
    # Nilpotent block includes chains of sizes 3,2,1 and unequal arrow contents.
    N=zeros(6); N[0,1]=1+a;N[1,2]=1+b;N[3,4]=1+c
    U=Matrix([[a,d,1,c,0,2*e],[b,a,0,0,e,d]])
    A=(-4*eye(2)).row_join(U).col_join(zeros(6,2).row_join(N))
    # Change the integer basis nonorthogonally to exercise both metric flags.
    T=eye(8);T[3,0]=1;T[7,1]=d;T[2,5]=e
    A=T*A*T.inv(); C=A+4*eye(8)
    ds,Z,W=smith(A); es,KL,KR=smith(C)
    I=abs(int((KL.T*KR).det()))
    assert I*prod(es)==4**6
    def kernel_glue(A,K,delta):
        image,rem=divmod(delta,index(A.row_join(K)));assert rem==0
        i0,rem=divmod(16,image);assert rem==0
        return i0
    i0=kernel_glue(A,KR,prod(ds))
    i1=kernel_glue(A.T,KL,prod(ds))
    assert I%i0==I%i1==0
    fs,VL,VR=smith(Z.T*W)
    assert prod(fs)*I>=i0*i1
    assert height(Z)*height(W)>=prod(fs)**2*height(Z*VL)*height(W*VR)
    B=sum(min(2,val(v)) for v in ds)
    assert i0*(2**B)>=16 and i1*(2**B)>=16
    for q in (1,3,6,32,33):
        S=sum(min(q,max(val(v)-2,0)) for v in es)
        O=sum(max(val(v)-2-q,0) for v in es)
        assert S==2*(len(ds)-2)+4-val(I)-B-O
    subgroups.add((I,i0,i1,prod(fs)))
    count+=1
print(f"{count} exact integral mixed-chain matrices; {count*5} capped-length checks")
print(f"{len(subgroups)} distinct (I,I0,I0*,pairing torsion order) quadruples")
print("glue determinant, both kernel indices, pairing order, radical volume: PASS")
