#!/usr/bin/env python3
"""Offline checks for rational lifted kernels; Python >=3.9, standard library only."""
from itertools import combinations, product
from fractions import Fraction
from math import comb
import random

def rk(A):
    a=[list(map(Fraction,row)) for row in A]
    k=0
    for j in range(len(a[0])):
        p=next((i for i in range(k,len(a)) if a[i][j]),None)
        if p is None: continue
        a[p],a[k]=a[k],a[p]
        for i in range(k+1,len(a)):
            if a[i][j]:
                u=a[i][j]/a[k][j]
                a[i]=[x-u*y for x,y in zip(a[i],a[k])]
        k+=1
        if k==len(a): break
    return k

def det(A):
    a=[list(row) for row in A]; n=len(a)
    sign,prev=1,1
    for k in range(n-1):
        p=next((i for i in range(k,n) if a[i][k]),None)
        if p is None: return 0
        if p!=k:
            a[k],a[p]=a[p],a[k]; sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                v,rem=divmod(a[i][j]*a[k][k]-a[i][k]*a[k][j],prev)
                assert not rem
                a[i][j]=v
            a[i][k]=0
        prev=a[k][k]
    return sign*a[-1][-1]

def prod(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def transfer_tests():
    rng=random.Random(8746506); num=0; nonzero=0
    for n in range(2,7):
        for v in range(n):
            for z in range(6):
                A=[[rng.randrange(-4,5) for _ in range(v)] for _ in range(n)]
                H=[[rng.randrange(-4,5) for _ in range(n)] for _ in range(v)]
                F=prod(A,H) if v else [[0]*n for _ in range(n)]
                M=[[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
                B=[[rng.randrange(-10**65,10**65+1) for _ in range(n)] for _ in range(n)]
                t=rk(F)
                for Q in (2,6,31,60,210,4096):
                    X=[[F[i][j]+Q*M[i][j]+Q**2*B[i][j] for j in range(n)] for i in range(n)]
                    # Only terms containing exactly t residual columns contribute initially.
                    c=sum(det([[F[i][j] if j in pick else M[i][j] for j in range(n)]
                               for i in range(n)]) for pick in combinations(range(n),t))
                    assert (det(X)-Q**(n-t)*c)%Q**(n-t+1)==0
                    nonzero+=bool(c);num+=1
    assert nonzero
    return num,nonzero

def dims(ds):
    """For every labeled allocation of components to the three supports or unused,
    check the consequences. Max relaxed k per signed support case, not actual rank."""
    N=sum(ds); d=sorted(ds,reverse=True); W=N-sum(d[:2])
    ans=[0,0]
    for asn in product(range(4),repeat=len(ds)):
        w=[sum(a for a,b in zip(ds,asn) if b==i) for i in range(4)]; u=w[3]
        for strict in range(2):
            k=max(0,min(min(w[:3])-strict,min((z+u)//2 for z in w[:3])))
            assert k<=W//2 and 4*k<=N
            if strict and k: assert 4*k+2<=N
            ans[strict]=max(ans[strict],k)
    return tuple(ans)

def qthreshold(n,C):
    """Smallest q>=1 satisfying the sufficient bound, by integer comparisons."""
    def fits(q):
        return all((1<<(2*q))*t**t>comb(n,t)**2*C**(2*t) for t in range(1,n+1))
    q=1
    while not fits(q): q+=1
    return q

# Represent the group elements by signed quaternion units.
# 0..3 encode (1,i,j,k); 4..7 same four with a minus sign.
def qmul(a,b):
    ea,eb=a&3,b&3
    neg=(a>>2)^(b>>2)
    if ea and eb:
        neg ^= (ea==eb or (ea,eb) in ((2,1),(3,2),(1,3)))
    return (ea^eb)+4*neg

def quaternion():
    G=range(8)
    assert all(qmul(qmul(a,b),c)==qmul(a,qmul(b,c)) for a,b,c in product(G,repeat=3))
    assert qmul(1,1)==qmul(2,2)==4 and qmul(1,2)!=qmul(2,1)
    H={0,1,4,5}; a=2
    P={g:[[int(qmul(g,x)==y) for x in G] for y in G] for g in G}
    assert all(prod(P[g],P[h])==P[qmul(g,h)] for g,h in product(G,repeat=2))
    assert all(qmul(g,h)==qmul(h,g) for g,h in product(H,repeat=2))
    assert {qmul(a,g) for g in H}==set(G)-H
    out={}
    for Q in (2,3,6,31,128):
        energy=0
        for h in H:
            ah=qmul(a,h); B=P[ah]
            # The high slice equals I+QP_a times P_h; the low slice is its 1/Q multiple.
            U=[[P[h][i][j]+Q*P[ah][i][j] for j in G] for i in G]
            Ue=[[P[0][i][j]+Q*P[a][i][j] for j in G] for i in G]
            assert prod(Ue,P[h])==U
            assert U==[[Q*P[ah][i][j]+P[h][i][j] for j in G] for i in G]
            assert [[U[i][j]-P[h][i][j]-Q*B[i][j] for j in G] for i in G]==[[0]*8 for _ in G]
            D=[[U[i][j]-Q*P[ah][i][j] for j in G] for i in G]
            energy+=sum(x*x for row in D for x in row)
        assert energy==32 and det(Ue)!=0
        out[Q]=(energy,det(Ue))
    return out

def main():
    nt,pos=transfer_tests()
    print("pencil congruences (65-digit corrections), number / nonzero coefficient:",nt,pos)
    assert dims([1,1,1,1])==(1,0)
    assert dims([4,1,1,1,1])==(1,1)
    for p in (2,3,5,7,11):
        for a in (1,2,3,4):
            ds=[1]+[(p-1)*p**j for j in range(a)]
            k,_=dims(ds)
            if a<3: assert k==0
            else: assert k<=p**(a-2)//2
    print("two lift capacity bounds: 20 cyclic prime-power cases, Klein four, Q8")
    print("non-split Q8 fold (Q: (energy, determinant of identity high slice)):",quaternion())
    print("sufficient dyadic q for C=n, not proved minimal:",{n:qthreshold(n,n) for n in (2,4,8,9,25,27)})
    print("PASS. Finite tests only; no Lean result or smallest-rank certificate.")
if __name__=="__main__": main()
