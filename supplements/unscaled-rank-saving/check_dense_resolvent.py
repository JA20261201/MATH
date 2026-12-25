#!/usr/bin/env python3
"""Exact finite checks of the dense rational resolvent construction (not proof)."""
from fractions import Fraction as F
from math import lcm

def tr(A): return [list(x) for x in zip(*A)]
def mm(A,B): return [[sum((a*b for a,b in zip(x,y)),F(0)) for y in tr(B)] for x in A]
def sc(a,A): return [[a*x for x in row] for row in A]
def ad(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def eye(d): return [[F(i==j) for j in range(d)] for i in range(d)]
def inv(A):
    d=len(A); rows=[list(x)+e for x,e in zip(A,eye(d))]
    for i in range(d):
        k=next(k for k in range(i,d) if rows[k][i])
        rows[i],rows[k]=rows[k],rows[i]
        rows[i]=[v/rows[i][i] for v in rows[i]]
        for k in range(d):
            if k==i: continue
            a=rows[k][i]
            rows[k]=[v-a*w for v,w in zip(rows[k],rows[i])]
    assert [row[:d] for row in rows]==eye(d)
    return [row[d:] for row in rows]
def rank(A):
    A=[list(row) for row in A]
    h=0
    for i in range(len(A[0])):
        candidates=[j for j in range(h,len(A)) if A[j][i]]
        if not candidates: continue
        k=candidates[0]; A[h],A[k]=A[k],A[h]
        A[h]=[v/A[h][i] for v in A[h]]
        for j in range(h+1,len(A)):
            a=A[j][i]; A[j]=[v-a*w for v,w in zip(A[j],A[h])]
        h+=1
        if h==len(A): break
    return h
def charpoly(A):
    # Faddeev–LeVerrier: coefficients in descending order.
    d=len(A); B=eye(d); c=[F(1)]
    for k in range(1,d+1):
        C=mm(A,B)
        coeff=-sum(C[i][i] for i in range(d))/k
        B=ad(C,sc(coeff,eye(d)))
        c.append(coeff)
    return c

def check(r,weights,q_list):
    d=r+1; ident=eye(d)
    V=[[F((-j)**i) for j in range(d)] for i in range(d)]
    shift=[[F(i==j+1) for j in range(d)] for i in range(d)]
    N=mm(mm(inv(V),shift),V)
    Pi=[inv(ad(ident,sc(j,N))) for j in range(d)]
    H0=[[-sum(F(i**k*j**(r-k)) for k in range(d))/weights[0] for j in range(d)] for i in range(d)]
    G0=inv(H0)
    eta=[w/weights[0] for w in weights]
    M=lcm(*(v.denominator for j in range(d)
            for B in [sc(eta[j],mm(Pi[j],G0)),sc(eta[j],mm(mm(Pi[j],N),G0))]
            for row in B for v in row))
    p=[[F(i==0)] for i in range(d)]
    samples=[]
    for q in q_list:
        Q=2**q
        s=2**((q+r-1)//r)
        b=s**r//Q
        assert b*Q==s**r
        G=sc(b*M**r,mm(ad(ident,sc(M*s,N)),G0))
        B=[sc(eta[j],mm(Pi[j],G)) for j in range(d)]
        assert all(v.denominator==1 for Bj in B for row in Bj for v in row)
        assert all(Bj==tr(Bj) for Bj in B)
        w=inv(G)[0]
        for j in range(d):
            assert w[j]==-F(Q)/weights[0]*sum(F(j,M*s)**k for k in range(d))
        lam=[-Q*eta[j]/w[j] for j in range(d)]
        A=[ad(sc(Q,B[j]),[[lam[j] if i==j==k else F(0) for k in range(d)] for i in range(d)]) for j in range(d)]
        P=ad(ident,sc(-1/w[0],mm(p,[w])))
        Np=mm(P,N)
        assert A[0]==sc(Q,mm(P,G))
        for j in range(d):
            assert mm(ad(ident,sc(j,Np)),A[j])==sc(eta[j],A[0])
            assert mm(A[j],tr([w]))==[[F(0)] for i in range(d)]
        assert rank(A[0])==r
        flat=[[A[j][i][k] for i in range(d)] for j in range(d) for k in range(d)]
        assert rank(flat)==r
        assert charpoly(Np)==[F(-1,M*s)**k for k in range(d)]+[F(0)]
        odd=lam[1].denominator
        while odd%2==0: odd//=2
        assert odd>1
        assert max(abs(lam[j]-weights[j]) for j in range(d))<=max(abs(w) for w in weights)*F(r*r,M*s)
        samples.append((q,M,b,len(str(odd))))
    return samples

if __name__=='__main__':
    cases=[(2,[F(1)]*3,[8,11]),(3,[F(2,3),F(-5,7),F(3),F(-1,2)],[12,14]),
           (4,[F(1)]*5,[16,19]),(7,[F(1)]*8,[28,29,32])]
    for r,weights,qs in cases:
        results=check(r,weights,qs)
        print(f'r={r}: PASS; (q,M,b,odd denominator digits)={results}')
    print('All exact slice, rank, compression, characteristic-polynomial and denominator checks passed.')
