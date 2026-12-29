#!/usr/bin/env python3
"""Independent exact scalar/grid/commutation checks; stdlib only.
Finite regression, not the proof of the asymptotic support theorem.
"""
from fractions import Fraction
from math import gcd
from itertools import product

def parameters(u):return 2*(u*u+u+1),2*(u*u-u+1),-u*u
def M(u):
    a,b,c=parameters(u)
    return [[0,1,1,1],[1,a,0,0],[1,0,b,0],[1,0,0,c]]
def det(A):
    a=[list(map(Fraction,row)) for row in A]; d=Fraction(1)
    for j in range(len(a)):
        i=next((i for i in range(j,len(a)) if a[i][j]),None)
        if i is None:return 0
        if i!=j:a[i],a[j]=a[j],a[i];d=-d
        d*=a[j][j]
        for i in range(j+1,len(a)):
            z=a[i][j]/a[j][j];a[i]=[x-z*y for x,y in zip(a[i],a[j])]
    return d
def adj(A):return [[(-1)**(i+j)*det([[A[s][t] for t in range(len(A)) if t!=i] for s in range(len(A)) if s!=j]) for j in range(len(A))] for i in range(len(A))]
def mm(A,B):return [[sum(a*b for a,b in zip(r,s)) for s in zip(*B)] for r in A]

def check(k):
    u=2**k; t=u*u;Q=t**3;a,b,c=ns=parameters(u)
    assert a*b+b*c+c*a==4 and a*b*c==-4*u*u*(u**4+u*u+1)
    v=[a*b*c//4,-b*c//4,-a*c//4,-a*b//4]
    assert gcd(*v)==1 and [sum(x*y for x,y in zip(row,v)) for row in M(u)]==[-1,0,0,0]
    assert det(M(u))==-4
    central=[Q*Q//ni for ni in ns];private=[Q//(ni*ni) for ni in ns]
    assert private==[u*u//4-u//2,u*u//4+u//2,u*u]
    assert min(private)>0 and all(x%2==0 for x in private)
    assert central[0]%2==central[1]%2==1 and central[2]%2==0
    Y={z:0 for z in product(range(4),repeat=3)}
    for i,(ni,ce,pr) in enumerate(zip(ns,central,private),1):
        X=[1]+[ni if j==i else 0 for j in range(1,4)]
        out=[ce]+[pr if j==i else 0 for j in range(1,4)]
        for x,y,z in Y:Y[x,y,z]+=X[x]*X[y]*out[z]
    assert gcd(*Y.values())%4==2
    # Symmetry, exact common kernel and an invertible output marker.
    for y,z in product(range(4),repeat=2):assert sum(v[i]*Y[i,y,z] for i in range(4))==0
    marker=[[Y[i,i,j] for j in range(1,4)] for i in range(1,4)]
    assert det(marker)!=0
    # Conservative uniform entrywise error bound from floor rounding.
    bound=0
    for (i,j,z),val in Y.items():
        target=int(i==j==z)*(-1 if z==0 else 1)
        corr=M(u)[i][j] if z==0 else 0
        e=Fraction(val,Q)-target-Q*corr
        bound=max(bound,abs(e)*t)
    assert bound<9
    print(f'k={k} p_min={6*k-1} all grid identities, exact rank3, scaled max error <9')
def main():
    for k in range(2,17):check(k)
    for u,v,w in ((4,8,16),(16,4,8),(8,16,4),(4,32,8),(32,8,16)):
        A=M(u);B=M(v);W=adj(M(w)) # 4*M(w)^(-1) = -adj(M(w))
        J=[[-x for x in row] for row in W]
        P=mm(mm(A,J),B);S=mm(mm(B,J),A)
        assert P[1][2]-S[1][2]==8*w*w*(u-w)*(v-w)*(v-u)!=0
        print(f'noncommutation u={u} v={v} w={w}: exact certificate')
if __name__=='__main__':main()
