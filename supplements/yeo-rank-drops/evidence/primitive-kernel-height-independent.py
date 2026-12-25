"""Exact determinantal normalization, common-mark budget, and two-path example. Python 3 + SymPy."""
from itertools import combinations
from math import prod
from random import Random
from sympy import Matrix, eye, diag, zeros, ZZ
from sympy.matrices.normalforms import smith_normal_form

def comp(m, edges):
    root=list(range(m))
    def find(x):
        while x!=root[x]:
            root[x]=root[root[x]]
            x=root[x]
        return x
    for i,j in edges:
        x,y=find(i),find(j)
        if x!=y: root[x]=y
    return len({find(x) for x in range(m)})

def unimod(m,rng):
    P=eye(m)
    for _ in range(3*m):
        x,y=rng.sample(range(m),2)
        if rng.randrange(4)==0: P.row_swap(x,y)
        else:
            a=rng.choice([-1,1])
            P[x,:]=P[x,:]+a*P[y,:]
    return P

def main():
    rng=Random(20261225); blocks=pairs=legal=nonunit=0
    for n in range(2,7):
        for trial in range(9):
            g=1+rng.randrange(min(3,n-1)); r=n-g
            U,V=unimod(n,rng),unimod(n,rng)
            ss=[1+rng.randrange(4) for _ in range(r)]; delta=prod(ss)
            C=U*diag(*(ss+[0]*g))*V
            L,R=U.inv().T[:,r:],V.inv()[:,r:]
            A=C-4*eye(n); edges=[(i,j) for i in range(n) for j in range(n) if A[i,j]]
            if comp(n,edges)>1: continue
            blocks+=1
            for Ii in combinations(range(n),g):
                Lh=abs(L.extract(Ii,range(g)).det())
                Ic=[i for i in range(n) if i not in Ii]
                for Jj in combinations(range(n),g):
                    Rh=abs(R.extract(Jj,range(g)).det()); Jc=[j for j in range(n) if j not in Jj]
                    a=abs(C.extract(Ic,Jc).det()); pairs+=1
                    assert a==delta*Lh*Rh
                    if a==0: continue
                    legal+=1; nonunit+=int(bool(Lh*Rh>1))
                    unmarked=[(i,j) for i,j in edges if i not in Ii and j not in Jj]
                    c=comp(n,unmarked); b=sum(abs(A[i,j]) for i,j in unmarked)-(n-c)
                    assert b>=0
                    # d^r *(1+1/d)^b divided by Lh*Rh bounds the divisor.
                    assert a*4**b<=4**r*5**b
    print('connected blocks:', blocks,'tested cofactors:',pairs,'nonzero:',legal,'height product >1:',nonunit)
    for d in (2,4,8):
        for l in range(2,7):
            P=d*eye(l)
            for i in range(l-1):P[i,i+1]=1
            C=diag(zeros(1),P,P); C[0,1]=C[0,1+l]=1
            S=smith_normal_form(C,domain=ZZ)
            assert sorted(abs(x) for x in S.diagonal())==[0]+[1]*(2*l-1)+[d**l]
            v=Matrix([d**l]+[(-1)**i*d**(l-i) for i in range(1,l+1)]*2)
            assert v.T*C==zeros(1,2*l+1)
            assert C[1:,1:].det()==d**(2*l)
    print('two-path Smith and primitive-height witnesses: 15 passed')
if __name__=='__main__': main()
