#!/usr/bin/env python3
"""Small exact controls; not a proof of the unrestricted inequalities."""
from itertools import product
from math import gcd
from functools import reduce
from sympy import Matrix, eye, zeros, diag, ZZ
from sympy.matrices.normalforms import smith_normal_form

def rank0(M): return M.cols-M.rank()
def length(M,q=32):
    D=smith_normal_form(M,domain=ZZ)
    def f(d):
        if not d:return q
        n=abs(int(d));v=(n&-n).bit_length()-1
        return max(0,min(q,v-2))
    return sum(f(D[i,i]) for i in range(M.rows))
def E(M):return sum(int(v)**2 for v in M)
def cert(B,D,T):
    C=B.row_join(T).col_join(zeros(D.rows,B.cols).row_join(D))
    return rank0(C)>=max(rank0(B),rank0(D))
b=0
for vals in product((-1,0,1),repeat=3):
    x,y,t=vals
    for n in (1,2):
        B=diag(x,*([0]*(n-1)));D=diag(y,*([0]*(n-1)))
        for T in (t*eye(n),t*Matrix.ones(n,n)):
            assert cert(B,D,T);b+=1
changes=0;pay=0;null=0
for a,b0,u,v,t in product((-2,0,2),repeat=5):
    W=Matrix([[1]])
    A=Matrix([[a-4,a,u],[b0,b0-4,v],[t,t,1]])
    C=A+4*eye(3); A1=Matrix([[a+b0-4,u+v],[t,1]])
    C1=A1+4*eye(2);X=Matrix([1,-1,0])
    assert C*X==zeros(3,1)
    assert E(A)-E(A1)==16+(a-b0)**2+t*t-2*u*v
    assert length(C)<=32+length(C1)
    if C.row_join(X).rank()>C.rank():
        assert rank0(C1)==rank0(C)-1;null+=1
        if E(A1)<=E(A)-16:pay+=1
    changes+=1
assert (3**11)<(2**11)*128
print("block-extension checks:",b,"contractions:",changes,"transverse:",null,"paying:",pay)
print("residual determinant contradiction: 3^11 =",3**11,"<",128*(2**11))
