#!/usr/bin/env python3
"""Exact opening of every rational rank-one factor in the prime-power-to-global construction.
Python stdlib only. Finite diagnostics, not a general theorem prover. Run without -O.
"""
from fractions import Fraction as F
from itertools import product
from math import prod, gcd
from collections import Counter
from random import Random
from copy import deepcopy

V=range(3); words=list(product(V,repeat=3))
E=[(i,(i+1)%3,(i-1)%3) for i in V]
O=[(i,(i-1)%3,(i+1)%3) for i in V]
basis=lambda i, a=1:[a*(j==i) for j in V]
Z=[[0,0,0]]*3

def materialize(terms):
    return [sum(u[i]*v[j]*w[k] for u,v,w in terms) for i,j,k in words]
def vector(b,c):
    d=dict(zip(E+O,b+c)); return [d.get(key,0) for key in words]
def scale(a,w): return [a*x for x in w]
def congruence(x,h,q):
    return all(F(z).denominator==1 and (z-y)%q==0 for z,y in zip(x,h))
def cor_tri(i,j,k,a): return [basis(i,a),basis(j),basis(k)]

def rotate(key,m,shift):
    return tuple((key[(m+j)%3]-shift)%3 for j in V)

def canonical(h,p,q):
    # modulus-specific coordinate change, inverse rotation acts on the factors below
    for m,s in product(V,repeat=2):
        dd={rotate(key,m,s):h[n]%q for n,key in enumerate(words)}
        b=[dd[key] for key in E]; c=[dd[key] for key in O]
        if all(a%p for a in (b[1],b[2],c[1],c[2])):
            return m,s,b,c
    raise ValueError('outside the covered local stratum')

def split_star(b,c,q):
    # Eigenvectors and dual rows are displayed explicitly, avoiding field/algebra packages.
    b1,b2,c1,c2=b[1],b[2],c[1],c[2]
    assert all(a for a in [b1,b2,c1,c2])
    r0=[F(-1,q*c1),0,1]
    t0=[[0,1,0],[c1,0,-q*c1*b1],r0]
    ret=[t0]
    for sign in (1,-1):
        r=[F(1,2*q*c1*b2),F(sign,2*c1),0]
        ret.append([[0,1,sign],[c1*b2,sign*q*b2*c2*c1,0],r])
    actual=materialize(ret)
    z=vector([0,b1,b2],[0,c1,c2])
    z[words.index((1,1,1))]+=q*b2*c2; z[words.index((1,2,2))]-=q*c1*b1
    assert actual==z
    return ret

def local(h,p,q):
    m,s,b,c=canonical(h,p,q)
    a,f=b[0],c[0]
    D=(prod(b)-prod(c))%q
    nlive=sum(x%q!=0 for x in [a,f,D])
    assert nlive in (0,2,3)
    n=(7+nlive)//2
    if not a or not f:
        terms=split_star(b,c,q)
        if a:terms.append(cor_tri(*E[0],a))
        if f:terms.append(cor_tri(*O[0],f))
    else:
        r=[0]+[b[i]*pow(c[i],-1,q)%q for i in (1,2)]
        v=[1,pow(r[2],-1,q),r[1]]
        u=[b[i]*pow(v[(i+1)%3],-1,q)%q for i in V]
        terms=[]
        for ss,tt in product((-1,1),repeat=2):
            x=(1,ss,tt)
            terms.append([[u[i]*x[i] for i in V],[v[i]*x[i] for i in V],scale(F(ss*tt,4),x)])
        if D:terms.append(cor_tri(*O[0],c[0]-u[0]*v[2]))
    assert len(terms)==n and congruence(materialize(terms),vector(b,c),q)
    original=[[[term[(j-m)%3][(a-s)%3] for a in V] for j in V] for term in terms]
    assert congruence(materialize(original),h,q)
    return original,n

def vp_int(n,p):
    if not n:raise ValueError('zero')
    s=0
    while n%p==0:n//=p; s+=1
    return s
def residue(z,m):
    a=F(z)
    assert gcd(a.denominator,m)==1
    return a.numerator*pow(a.denominator,-1,m)%m
def crt(vals,mods):
    z,M=0,1
    for x,m in zip(vals,mods):
        z+= M*((x-z)*pow(M,-1,m)%m); M*=m
    assert all((z-x)%m==0 for x,m in zip(vals,mods))
    return z-M if 2*z>M else z

def glue(h,qs):
    ps=[p for p,q in qs]; Q=prod(q for p,q in qs)
    assert len(set(ps))==len(ps) and all(q==p**vp_int(q,p) for p,q in qs)
    got=[local(h,p,q) for p,q in qs]
    ranks=tuple(n for t,n in got); r=max(ranks)
    ts=[t+[Z]*(r-len(t)) for t,n in got]
    e=[max((vp_int(F(z).denominator,p) for term in t for v in term for z in v),default=0)
       for t,p in zip(ts,ps)]
    den=prod(p**a for p,a in zip(ps,e))
    mods=[q*p**(3*a) for (p,q),a in zip(qs,e)]
    res=[]
    for l in range(r):
        integral=[[crt([residue(den*t[l][j][k],m) for t,m in zip(ts,mods)],mods)
                  for k in V] for j in V]
        res.append([[F(a,den) for a in v] for v in integral])
    H=materialize(res)
    assert congruence(H,h,Q)
    return ranks,den,res,list(map(int,H))

def koszul_factors(h,p,q):
    # Count nonzero invariant factors mod p^nu using separate row AND column operations.
    L=[[0]*9 for _ in range(9)]
    for (i,j,k),hh in zip(words,h):
        for u in V:
            if u==i:continue
            t=3-u-i
            L[3*t+k][3*u+j]+=hh*(1 if (u-i)%3==1 else -1)
    n=0
    for l in range(9):
        entries=[(gcd(L[i][j],q),i,j) for i,j in product(range(l,9),repeat=2)]
        v,i,j=min(entries)
        if v==q:break
        L[i],L[l]=L[l],L[i]
        for row in L:row[j],row[l]=row[l],row[j]
        w=L[l][l]
        L[l]=[(x*pow(w//v,-1,q))%q for x in L[l]]
        for i in range(l+1,9):
            assert L[i][l]%v==0
            coeff=L[i][l]//v
            L[i]=[(x-coeff*y)%q for x,y in zip(L[i],L[l])]
        for j in range(l+1,9):
            assert L[l][j]%v==0
            coeff=L[l][j]//v
            for row in L:row[j]=(row[j]-coeff*row[l])%q
        n+=1
    return n

def audit(h,fac):
    ranks,den,terms,H=glue(h,fac)
    # Rebuild Koszul after transporting the local configuration to canonical coordinates:
    for (p,q),r in zip(fac,ranks):
        m,s,b,c=canonical(h,p,q)
        n=koszul_factors(vector(b,c),p,q)
        assert (1+n)//2==r
    return ranks,den,terms,H

def fixtures(verbose=False):
    # q=6 switch rank-3 local deficient modes so no word vanishes globally;
    # q=6 mixed split-unit/either-nonunit rank 4, despite global all-live mismatch;
    # q=72 last-digit rank-5 branch despite scalar Koszul determinant vanishing at 8.
    samples=[([4,1,3],[4,3,1],[(2,2),(3,3)],(3,3)),
             ([1,1,1],[3,1,1],[(2,2),(3,3)],(4,4)),
             ([2,1,1],[6,1,1],[(2,8),(3,9)],(5,5))]
    for b,c,fac,expected in samples:
        ranks,D,T,H=audit(vector(b,c),fac); assert ranks==expected
        print(f'Q={prod(q for _,q in fac)} b={b} c={c}, local ranks={ranks}, global terms={len(T)}, denominator D={D}; 27 integer residues match')
        if verbose:print('rational factors:',T,'integral tensor:',H)
    # All 16*81 possible pairs of exceptional weights at q=4 and q=9,
    # independent unit side weights; vary local exceptional slot/letter.
    rng=Random(1798575); counts=Counter()
    for a,f,A,F0 in product(range(4),range(4),range(9),range(9)):
        cfg=[(2,4,a,f),(3,9,A,F0)]; tensors=[]
        for p,q,b0,c0 in cfg:
            unit=[u for u in range(1,q) if u%p]
            z=vector([b0,rng.choice(unit),rng.choice(unit)],[c0,rng.choice(unit),rng.choice(unit)])
            m,s=rng.randrange(3),rng.randrange(3)
            tensors.append([z[words.index(rotate(key,m,s))] for key in words])
        h=[crt(list(v),[4,9]) for v in zip(*tensors)]
        ranks,D,T,H=audit(h,[(2,4),(3,9)])
        counts[ranks]+=1
    assert len(counts)==9
    print('All nine ordered ranks at (4,9), varying orientations, exact checks:',sorted(counts.items()),'total',sum(counts.values()))
    # Nonprimitive modulus, three or four independent factors, arbitrary residue-pattern tests.
    for qs in [[(2,8),(3,27),(5,25)],[(2,2),(3,3),(5,5),(7,7)]]:
        for _ in range(120):
            ts=[]
            for p,q in qs:
                units=[i for i in range(1,q) if i%p]
                core=lambda:[rng.randrange(q),rng.choice(units),rng.choice(units)]
                z=vector(core(),core()); m,s=rng.randrange(3),rng.randrange(3)
                ts.append([z[words.index(rotate(k,m,s))] for k in words])
            h=[crt(v,[q for _,q in qs]) for v in zip(*ts)]
            audit(h,qs)
        print(f'120 multi-prime cases at Q={prod(q for _,q in qs)}, all rational-factor expansions and local Koszul counts passed')
    # Field mismatch example, I,J mod3: no eigenvalue over F3. Rank-3 formula below for complex multiplication.
    assert all((x*x+1)%3 for x in range(3))
    for a,b,c,d in product(range(-2,3),repeat=4):
        p1,p2,p3=a*c,b*d,(a+b)*(c+d)
        assert (p1-p2,p3-p1-p2)==(a*c-b*d,a*d+b*c)
    print('Control I,J modulo 3: irreducible residue polynomial and rational three-product identity checked.')
    print('Finite diagnostics; universal statements use the written proofs.')
if __name__=='__main__': 
    import sys
    assert __debug__
    fixtures('--print-witness' in sys.argv)
