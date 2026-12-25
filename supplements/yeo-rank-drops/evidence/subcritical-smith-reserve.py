#!/usr/bin/env python3
"""Exact controls for subcritical reserve identities and torsion-sensitive deflation.

No third-party modules. Finite instances are controls, not the general proof.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product, permutations
from math import gcd, prod
from random import Random

def positive(x):
    return max(0, x)

def resource(es, q, delta, tminus=()):
    es = sorted(es, reverse=True)
    assert 4 <= q <= 34
    H = sum(e >= q+2 for e in es)
    assert 0 <= delta < H and len(tminus) <= delta
    t = sorted(tminus, reverse=True) + [0]*len(es)
    mt = sum(36-e for e in es if e >= q+2)
    mg = sum(36-min(e,36) for e in es[delta:] if e >= q+2)
    signed_old, signed_new, signed_sharp = [], [], []
    for j in (1,2):
        Q = 36-2*j
        w = [positive(min(e,36)-2*j) for e in es]
        B = sum(w[delta:])
        Bstar = sum(z-min(z,v) for z,v in zip(w,t))
        assert Bstar >= B
        T = sum(positive(e-2*j) for e in es)
        S = sum(positive(e-2*j) for e in es if e < q+2)
        assert (Q*H-T, Q*(H-delta)-B) == (mt-S, mg-S)
        fac = Fraction(16,Q)
        signed_old.append(fac*max(mt-S,mg))  # old mixed group uses high summands only
        signed_new.append(fac*max(Q*H-T,Q*(H-delta)-B))
        signed_sharp.append(fac*max(Q*H-T,Q*(H-delta)-Bstar))
    S2 = sum(positive(e-4) for e in es if e < q+2)
    assert max([0]+signed_new) == max(0,Fraction(max(mt,mg)-S2,2))
    assert max(signed_sharp) <= max(signed_new) <= max(signed_old)
    return tuple(max([0]+z) for z in (signed_old,signed_new,signed_sharp))

def det(M):
    if not M:
        return 1
    if len(M) == 1:
        return M[0][0]
    if len(M) == 2:
        return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return sum(((-1)**j)*c*det([r[:j]+r[j+1:] for r in M[1:]]) for j,c in enumerate(M[0]) if c)

def finite_exps(C):
    n=len(C); prev=1; out=[]
    for k in range(1,n+1):
        g=0
        for I in combinations(range(n),k):
            for J in combinations(range(n),k):
                g=gcd(g,det([[C[i][j] for j in J] for i in I]))
        if g==0:
            break
        s=g//prev
        assert g%prev == 0 and s>0
        out.append((s & -s).bit_length()-1)
        prev=g
    return sorted(out,reverse=True)

def bino_certificate(n,odd):
    # The minor shifted by one column is lower triangular with diagonal ones.
    diag = [6 if odd and i==0 else 4 for i in range(n)]
    C = [[diag[i] if j==i else int(j==i+1) for j in range(n)] for i in range(n)]
    shifted=[r[1:] for r in C[:-1]]
    assert all(x==int(i==j) for i,r in enumerate(shifted) for j,x in enumerate(r) if j>=i)
    D=prod(diag)
    return (D & -D).bit_length()-1

if __name__ == "__main__":
    tests = 0
    values = [0,2,4,5,7,31,34,35,36,37,41]
    for q in (4,5,12,27,31,32,33,34):
        for n in range(1,5):
            for es in combinations_with_replacement(values,n):
                H=sum(e>=q+2 for e in es)
                for delta in range(H):
                    resource(es,q,delta,[3]*delta)
                    tests+=1
    rng=Random(72)
    matrices=0
    for _ in range(250):
        k,x,y=[rng.choice([1,2,4,8,16,32,64]) for _ in range(3)]
        u=[rng.randint(-3,3) for _ in range(5)]
        C=[[0,k,u[0],u[1]],[0,0,u[2],u[3]],[0,0,x,u[4]],[0,0,0,y]]
        es=finite_exps(C)
        p=finite_exps([r[2:] for r in C[2:]])
        nm=finite_exps([r[:2] for r in C[:2]])
        # General thresholds here to test saturation/capping, not only b=2.
        for cap in (2,4,7,10,36):
            for power in (0,1,2,4):
                w=[positive(min(e,cap)-power) for e in es]
                loss=sum(min(z,v) for z,v in zip(w,nm))
                actual=sum(positive(min(e,cap)-power) for e in p)
                assert actual>=sum(w)-loss>=sum(w[1:])
        matrices+=1
    e35,e5,e38=[bino_certificate(n,o) for n,o in ((18,1),(3,1),(19,0))]
    assert (e35,e5,e38)==(35,5,38)
    a=resource([e35]*3+[e5],33,0)
    b=resource([e38]+[e35]*3,33,1,())
    assert a[:2]==(Fraction(3,2),1)
    assert b==(Fraction(3,2),Fraction(3,2),Fraction(1,2))
    print("Profile identities and dominance:",tests,"PASS")
    print("Defective integral 4-by-4 examples:",matrices,"matrices x 20 cap/power pairs PASS")
    print("Bidiagonal minor/determinant valuations:",e35,e5,e38,"PASS")
    print("Strict reserve example (old / trimmed / kernel-aware):",*(str(x) for x in a))
    print("Strict intrinsic-deflation example (same order):",*(str(x) for x in b))

    high_checks=0
    for b,j,qstar in ((3,3,202),(4,4,1049)):
        Q=b+qstar-b*j
        D0=2**(2*b); m=b+qstar
        for L in (1,2,3):
            q=qstar-L; cutoff=b+q
            for _ in range(2000):
                es=sorted([rng.choice([0,b*j,b*j+1,cutoff-2,cutoff-1,cutoff,m-1,m,m+1,m+4]) for _ in range(7)],reverse=True)
                H=sum(e>=cutoff for e in es)
                if H==0: continue
                delta=rng.randrange(H)
                mt=sum(m-e for e in es if e>=cutoff)
                mg=sum(m-min(m,e) for e in es[delta:] if e>=cutoff)
                S=sum(positive(e-b*j) for e in es if e<cutoff)
                T=sum(positive(e-b*j) for e in es)
                B=sum(positive(min(m,e)-b*j) for e in es[delta:])
                assert (Q*H-T,Q*(H-delta)-B)==(mt-S,mg-S)
                assert max(mt,mg)-S<=L*H
                high_checks+=1
            for k in range(1,2+Q//(D0*L)):
                for h in range(k,k+12):
                    assert Q*(D0*(h-k)+1)>=D0*L*(h-1)
        print("One-bit fixed drops d =",2**b,"q =",qstar-1,"all k <=",1+Q//D0)
    print("Higher-base exact reserve/dominance controls:",high_checks,"PASS")

    def ln2unit(x):
        z=(x-1)/(x+1); s=2*sum((z**(2*i+1)/ (2*i+1) for i in range(32)),Fraction())
        return (s,s+2*z**65/(65*(1-z*z)))
    def lnexact(x):
        x=Fraction(x); k=0
        while x>=2: x/=2;k+=1
        assert x>=1
        lo,hi=ln2unit(x);ll,lh=ln2unit(Fraction(2))
        return lo+k*ll,hi+k*lh
    for b,q,vlo,vhi,ell,H0,gmax in ((3,201,"64.53","64.54",18,4,2),(4,1048,"256.90","256.92",56,5,3)):
        d=2**b; x=d*d; t=Fraction(q,b)
        dx=lnexact(x); tlo=Fraction(5*x,2)/dx[1];thi=Fraction(5*x,2)/dx[0]
        ahi=lnexact(Fraction(d+1,d))[1]/lnexact(d)[0]
        assert (1-ahi)*tlo/2>ell
        slo=shi=Fraction(x-1)
        for coeff,arg in ((".4591",x),(".0247",x-1),(".0874",2*x-1),(".0113",3*x-1),(".0113",5*x*x-5*x+1)):
            low,high=lnexact(arg);slo-=Fraction(coeff)*high;shi-=Fraction(coeff)*low
        vl,vh=Fraction(vlo),Fraction(vhi)
        assert vl < 1+(1+2/thi)*slo <= 1+(1+2/tlo)*shi < vh < t and vl>x
        for g in range(1,gmax+1):
            h=H0+g
            margin=1+ell+(1+t-x+ell*(vl-x))*h-t*g+ell*(t-vh)
            assert margin> (10 if b==3 else 14)
        print("Exact exceptional-hinge and integrality: d =",d,"q =",q,"fixed k <=",gmax+H0,"PASS")
