#!/usr/bin/env python3
"""Finite controls for rectangular sign-fold and sheared deletion; standard library only."""
from itertools import combinations, product, permutations
from math import gcd, ceil
from random import Random
from collections import Counter

INF=None
def det(a):
    if not a: return 1
    if len(a)==1: return a[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in a[1:]]) for j,x in enumerate(a[0]) if x)
def cut(a,I,J): return [[a[i][j] for j in J] for i in I]
def sm(a):
    # Exact gcd of all minors, no reliance on a Smith library.
    n=len(a); m=len(a[0]) if n else 0
    out=[]; prev=1
    for k in range(1,min(n,m)+1):
        z=0
        for I in combinations(range(n),k):
            for J in combinations(range(m),k):
                z=gcd(z,abs(det(cut(a,I,J))))
        if not z: break
        assert z%prev==0
        q=z//prev
        out.append((q&-q).bit_length()-1)
        prev=z
    return out+[INF]*(n-len(out))
def h(vals,M): return sum(v is None or v>=M for v in vals)
def tail(vals,b): return sum(max(0,v-b) for v in vals if v is not None)
def energy(a): return sum(x*x for row in a for x in row)
def shift(a,d): return [[v+(d if i==j else 0) for j,v in enumerate(row)] for i,row in enumerate(a)]
def fold(a,i,f):
    O=[k for k in range(len(a)) if k!=i]
    return [[a[k][l]-a[k][i]*f[j] for j,l in enumerate(O)] for k in O]
def one(a,d,count):
    n=len(a); C=shift(a,d); V=sm(C)
    for i in range(n):
        O=[k for k in range(n) if k!=i]; x=cut(a,O,O); av=[a[k][i] for k in O]
        D=sum(t*t for t in av); dots=[sum(t*row[j] for t,row in zip(av,x)) for j in range(len(O))]
        f=[(2*w+D)//(2*D) if D else 0 for w in dots]
        X=fold(a,i,f); W=sm(shift(X,d))
        for j,p in enumerate(dots):
            assert all(2*f[j]*p-f[j]**2*D>=2*k*p-k*k*D for k in range(f[j]-3,f[j]+4))
        naive=energy(a)-energy(x)
        assert energy(a)-energy(X)==naive+sum(2*k*w-k*k*D for k,w in zip(f,dots))
        for m in (1,2,3,4,6,12,35):
            assert h(W,m)>=h(V,m)-1
        count['sheared_coordinates']+=1
        if energy(a)-energy(X)>naive: count['strict_gain_coordinates']+=1
        if energy(a)-energy(X)>=d*d>naive: count['new_rank_paying_coordinates']+=1
    return V
def signcases(X,Y,d,count):
    n=len(X); s=len(Y[0]); C=shift(X,d); B=[x+y for x,y in zip(C,Y)]; V=sm(B)
    if INF in V: return
    rank=n-sm(C).count(INF); j=n-rank
    anygood=False
    for J in combinations(range(n),j):
        for P in permutations(range(s),j):
            A=[r[:] for r in X]
            for k,p in zip(J,P):
                dot=sum(X[l][k]*Y[l][p] for l in range(n))
                sg=-1 if dot>=0 else 1
                for l in range(n): A[l][k]+=sg*Y[l][p]
            C1=shift(A,d); tdet=det(C1)
            if not tdet: continue
            anygood=True
            assert energy(A)==energy(X)+sum(Y[l][p]**2 for p in P for l in range(n))-2*sum(abs(sum(X[l][k]*Y[l][p] for l in range(n))) for k,p in zip(J,P))
            for signs in product((-1,1),repeat=j):
                test=[r[:] for r in C]
                for k,p,sg in zip(J,P,signs):
                    for l in range(n): test[l][k]+=sg*Y[l][p]
                assert abs(det(test))==abs(tdet)
            W=sm(C1); b=d.bit_length()-1
            assert tail(V,b)<=tail(W,b)<=b*energy(A)
            for m in (b+1,b+2,b+3,b+8,b+33):
                assert h(V,m)<=h(W,m) and energy(A)>=ceil((m-b)/b)*h(V,m)
            count['full_rank_completion_bases']+=1
            count['positive_defect_bases']+=int(j>0)
    assert anygood

def test():
    c=Counter(); rng=Random(724041)
    for vals in product(range(-2,3), repeat=4):
        a=[list(vals[:2]),list(vals[2:])]
        for d in [2,4]: one(a,d,c)
    for n in [2,3,4]:
        for _ in range(80):
            d=rng.choice((2,4,8)); a=[[rng.randint(-4,4) for _ in range(n)] for _ in range(n)]
            one(a,d,c)
            # Original singular C by duplicating a random signed row; check finite-torsion injection under a basis deletion.
            M=shift(a,d); M[-1]=[rng.choice((-1,1))*v for v in M[0]] if n==2 else M[0][:]
            V=sm(M); g=V.count(INF)
            if not g: continue
            for I in combinations(range(n),g):
                O=[k for k in range(n) if k not in I]; B=cut(M,O,list(range(n))); VB=sm(B)
                if INF in VB: continue
                for m in [1,2,4,6,35]:
                    assert h(V,m)-g<=h(VB,m)
                assert tail(V,d.bit_length()-1)<=tail(VB,d.bit_length()-1)
                c['free_kernel_projections']+=1
    for n in [1,2,3]:
        for s in [1,2]:
            for step in range(100):
                d=rng.choice((2,4,8)); C=[[rng.randint(-5,5) for _ in range(n)] for _ in range(n)]
                if step%2==0: C[0]=[0]*n
                if n>=2 and step%4==0: C[1]=[0]*n
                if step%9==0: C[-1]=[0]*(n-1)+[2**35]
                Y=[[rng.randint(-3,3) for _ in range(s)] for _ in range(n)]
                signcases(shift(C,-d),Y,d,c)
    for d in [2,4,8]:
        # Vector supported on d unit entries, together with a genuinely nonnormal remainder. Couplings chosen so Av remains prescribed.
        v=[1]*d+[0,0]; n=len(v)
        for complementary in [False,True]:
            a=[[v[i]*v[j] if complementary else -v[i]*v[j] for j in range(n)] for i in range(n)]
            if complementary:
                for i in range(d): a[i][i]-=d
            a[-2][-1]=3; a[-1][-2]=-1
            a[-1][1]+=1; a[-1][2 if d>2 else 0]-=1
            # For d=2 keep pivot column clean too (the two external rows/cols stay non-symmetric).
            if d==2: a[-1][1]-=1; a[-1][0]+=1
            F=fold(a,0,v[1:])
            assert energy(a)-energy(F)==(0 if complementary else d*d)
            assert all(sum(a[i][j]*v[j] for j in range(n))==(0 if complementary else -d*v[i]) for i in range(n))
            if d<=4:
                VA=sm(shift(a,d)); VF=sm(shift(F,d))
                for m in [d.bit_length(),10,35]:
                    assert h(VF,m)==h(VA,m)-(0 if complementary else 1)
            c['clean_glued_examples']+=1
    for k in sorted(c):print(f"{k}: {c[k]}")
    print("PASS: exact integer determinants, folds and Frobenius identities; finite controls, not a general proof.")
if __name__=='__main__':test()
