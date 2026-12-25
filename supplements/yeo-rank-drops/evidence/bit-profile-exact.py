#!/usr/bin/env python3
"""Exact arithmetic checks for exponent resources; not a proof of matrix theorem."""
from itertools import combinations_with_replacement, product
from math import gcd
from fractions import Fraction as Q
from sympy import Matrix, ZZ, eye, zeros, diag
from sympy.matrices.normalforms import smith_normal_form, hermite_normal_form

def v2(x):
    x=abs(int(x)); assert x
    return (x & -x).bit_length()-1

def smith(A):
    S=smith_normal_form(A, domain=ZZ)
    return sorted([v2(S[i,i]) for i in range(min(S.shape)) if S[i,i] != 0], reverse=True)

def tail(e,s): return sum(max(0,x-s) for x in e)
def n(e,t): return sum(x>=t for x in e)
def padded(e,H): return (e+[0]*H)[:H]
def pairing(e,f,H,m): return all(a+b>=m for a,b in zip(padded(e,H), reversed(padded(f,H))))

def main():
    profiles=[list(reversed(a)) for l in range(5) for a in combinations_with_replacement(range(1,7),l)]
    nt=0; np=0
    # Exact top-cap formula, including empty head/tail and finite cap.
    for e in profiles:
        for m in range(1,7):
            u=[min(a,m) for a in e]
            for H in range(6):
                assert sum(u[:H]) == min(s*H+tail(u,s) for s in range(m+1)); nt+=1
    # Check all paired-vs-cut tests for short profiles. Independent search over feasible capped subgroup profiles.
    short=[e for e in profiles if len(e)<=3]
    for e,f,m in product(short,short,range(1,7)):
        for H in range(5):
            cut=min(n(e,t)+n(f,m-t+1) for t in range(1,m+1))
            assert pairing(e,f,H,m)==(H<=cut)
            # Capped subgroups are possible iff the monotone per-coordinate ranges intersect.
            lo=[max(0,m-x) for x in reversed(padded(f,H))]
            hi=[min(m,x) for x in padded(e,H)]
            assert pairing(e,f,H,m)==all(x<=y for x,y in zip(lo,hi)); np+=1
    print('integer top-cap checks',nt,'opposite-pair/cut checks',np)
    # Actual block witness: N has two length-1 factors after multiplying by d.
    N=diag(Matrix([[0,2],[0,0]]),Matrix([[0,2],[0,0]])); e=smith(4*eye(4)+N)
    assert e==[3,3,1,1]; u=[max(0,a-2) for a in e]
    assert min(s+tail(u,s) for s in range(4))==1
    assert min(s+tail(u,s) for s in range(0,6,2))==2
    # Direct full row-energy witness uses rational orthogonal projectors on primitive nil lattice.
    B=Matrix([[9,-3,-18,2],[-3,1,6,0],[0,0,100,-10],[0,0,-10,1]])
    L=Matrix([[1,0],[3,0],[0,1],[0,10]])
    assert B*L==L*Matrix([[0,2],[0,0]])
    assert B.charpoly().as_expr().factor()==B.charpoly().gen**2*(B.charpoly().gen-10)*(B.charpoly().gen-101)
    P=L*(L.T*L).inv()*L.T; E0=sum(x*x for x in P*B)
    assert E0==Q(2,5)
    small=smith(4*eye(4)+B); assert max(small)<34
    A=diag(B,B,Matrix([[2**34-4]])); h=n(smith(4*eye(A.rows)+A),34)
    assert h==1 and Q(1,2)<=2*E0<Q(1)
    print('q32 integer witness', 'nil exponents',e,'block exponents',small,'h',h,'full row energy',2*E0)
    # Profile strictness on actual integral primary blocks.
    for l,p,r,m in [(2,0,[2,2],5),(17,0,[18,17],35)]:
        J=zeros(l+1)
        for i in range(l-1): J[i,i+1]=1
        e=smith(4*eye(l+1)+J)
        f=smith(diag(*[2**a for a in r])); assert sum(e)+sum(f)>=2*m
        assert tail(e,2)+sum(f)>=2*(m-2)
        assert not pairing(e,f,2,m)
        print('profile obstructions',m,e,f)
    # Rational primary gluing: A=[[0,t],[0,a]], saturated L0,L1, B=L/(L0+L1), A annihilates B.
    ng=0; strict=0
    for d in [2,4,8]:
        for a in range(-12,13):
            if a in [0,-d]: continue
            for t in range(-6,7):
                e=smith(Matrix([[d,t],[0,d+a]])); e0=[v2(d)]; e1=[v2(d+a)]
                g=gcd(abs(a),abs(t)); glue=[v2(gcd(d,abs(a)//g))]
                for m in range(1,max(e)+4):
                    b=min(n(e0,m-s)+n(e1,m-s)+n(glue,s+1) for s in range(m))
                    assert n(e,m)<=b; ng+=1
                    strict+=int(b< min(n(e0,z)+n(e1,m-z+1) for z in range(1,m+1)))
    print('primary gluing profile checks',ng,'strict vs marginal bound',strict)
    print('PASS: exact integer/rational tests; no global q33 closure')
if __name__=='__main__': main()
