#!/usr/bin/env python3
"""Independent finite proof certificate: explicit integer matrix, Bareiss/gcd, no packages.
Use python3 -IB check_nine.py (no -O). The optional SymPy check is separate.
"""
from itertools import combinations
from math import gcd
DIM=9
D=190441
A=[
    [-2487, -2487, -3316, -3316, -471, -1413, -1413, -2355, -20724],
    [-2487, -2487, -3316, -3316, -471, -1413, -1413, -2355, -20724],
    [-3315, -3316, -4421, -4421, -628, -1884, -1884, -3140, -27632],
    [-3316, -3316, -4421, -4421, -628, -1884, -1884, -3140, -27632],
    [-471, -471, -628, -628, -89, -268, -268, -446, -3925],
    [-1413, -1413, -1884, -1884, -267, -803, -803, -1338, -11775],
    [-1413, -1413, -1884, -1884, -268, -803, -803, -1338, -11775],
    [-2355, -2355, -3140, -3140, -446, -1338, -1338, -2230, -19625],
    [-20724, -20724, -27632, -27632, -3925, -11775, -11775, -19625, -172700],
]
def det(X):
    x=[row[:] for row in X]
    n=len(x);sgn=1;prev=1
    for j in range(n-1):
        if not x[j][j]:
            r=next((i for i in range(j+1,n) if x[i][j]),None)
            if r is None: return 0
            x[j],x[r]=x[r],x[j];sgn=-sgn
        u=x[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                z=u*x[i][k]-x[i][j]*x[j][k]
                assert z%prev==0
                x[i][k]=z//prev
            x[i][j]=0
        prev=u
    return sgn*x[-1][-1]

def extract(X,I,J):return [[X[i][j] for j in J] for i in I]
def minors(X,k):
    H=list(combinations(range(len(X)),k))
    for I in H:
        for J in H:yield I,J,det(extract(X,I,J))

def run():
    from functools import reduce
    C=[[x+(D if i==j else 0) for j,x in enumerate(row)] for i,row in enumerate(A)]
    assert len(A)==DIM and all(len(row)==DIM for row in A)
    am=list(minors(A,8));assert len(am)==81 and not any(s for _,_,s in am)
    i,j,z=next((i,j,z) for i,j,z in minors(A,7) if z);assert z and det(A)==0
    print('rank A = 7: all 81 minors of size 8 vanish; 7-minor',i,j,'=',z)
    cm=list(minors(C,8));cs=[z for _,_,z in cm]
    assert len(cs)==81 and det(C)==0 and any(cs)
    T=reduce(gcd,cs)
    E=sum(x*x for row in A for x in row);s=1;k1=2;R=E-s*D**2
    assert R==2 and T==157*D**4 and T>D**k1*(D+1)**R
    # Verify characteristic polynomial through all 512 principal minors including the empty determinant.
    coeff=[1]+[(-1)**k*sum(det(extract(A,I,I)) for I in combinations(range(9),k)) for k in range(1,10)]
    assert coeff==[1,D]+[0]*8
    print('char(A)=x^8(x+d), rank C=8; nonzero 8-minors of C:',sum(z!=0 for z in cs),'of 81')
    print('d=',D,' energy=',E,' s=',s,' k1=',k1,' R=',R,sep='')
    print('gcd(all 81 maximal minors C) =',T,'= 157*d^4')
    B=D**k1*(D+1)**R
    print('proposed upper bound =',B,'; excess =',T-B)
    assert T-B==205194814851750524173593
    print('PASS: explicit counterexample; no search completeness or minimal-dimension claim.')
if __name__=='__main__':
    assert __debug__
    run()
