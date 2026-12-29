#!/usr/bin/env python3
"""Independent rank and cut symmetry audit using group-labeled rows/cols."""
from itertools import product
from fractions import Fraction
from math import prod

def label(w, ab, code):
    return next(r for r,x in enumerate(code) if all(w[i]==x[i] for i in ab))
def mat(cut, R, B, code, d=2):
    A=[[d*int(i==j) for j in range(9)] for i in range(9)]
    for D,s in [(R,1),(B,16)]:
        for cell,z in D.items():
            w=(cell//27,cell//9%3,cell//3%3,cell%3)
            i=label(w,(0,cut),code);j=label(w,[r for r in range(1,4) if r!=cut],code)
            A[i][j]+=s*z
    return A
def rank(A):
    # Exact fraction elimination, retaining a certificate minor in the
    # physical group labeling.
    A=[list(map(Fraction,row)) for row in A]; piv=[];rows=list(range(len(A)));d=1
    for j in range(len(A[0])):
        k=len(piv);i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None:continue
        rows[k],rows[i]=rows[i],rows[k];A[k],A[i]=A[i],A[k];piv.append(j)
        d*=A[k][j]
        for i in range(k+1,len(A)):
            s=A[i][j]/A[k][j]
            A[i]=[x-s*y for x,y in zip(A[i],A[k])]
    assert d.denominator==1
    return len(piv), rows[:len(piv)], piv, abs(d.numerator)
def main():
    code=[(x,y,(x+y)%3,(2*x+y)%3) for x,y in product(range(3),repeat=2)]
    R={4:1,15:1,20:1,41:1,52:1,64:1,75:-2};B={27:1,62:1}
    assert sum(x*x for x in R.values())==10
    results=[rank(mat(i,R,B,code)) for i in range(1,4)]
    for i,r in enumerate(results,1):print("cut",i,"rank, row labels, column labels, absolute minor determinant",r)
    assert [r[0] for r in results]==[6,6,8]
    forms=((1,0),(0,1),(1,1),(2,1))
    S=set()
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3==0:continue
        p=[]
        for x,y in forms:
            z=((x*a+y*c)%3,(x*b+y*d)%3)
            p.append(next(i for i,(u,v) in enumerate(forms) if z==(u,v) or z==(2*u%3,2*v%3)))
        S.add(tuple(p))
    assert len(S)==24
    def cut_id(s):
        if 0 not in s:s=set(range(4))-set(s)
        return next(x for x in s if x)
    cutmaps={tuple(cut_id({p[0],p[i]}) for i in (1,2,3)) for p in S}
    assert len(cutmaps)==6
    print(len(S),"line permutations,",len(cutmaps),"cut permutations")
if __name__=="__main__":main()
