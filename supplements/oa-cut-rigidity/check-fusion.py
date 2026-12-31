#!/usr/bin/env python3
"""Independent finite diagnostics for the Cycle 19 completion and sign arguments.

Enumerates candidate supports, not tensor decompositions or secant closures.
All field arithmetic on labels is explicit; signs are complex signs, not alphabet signs.
"""
from itertools import combinations
from math import comb

class Field:
    def __init__(self,p,tail):
        self.p,self.tail=p,tail
        self.s=len(tail)
        self.q=p**self.s
    def digits(self,x):
        return [(x//self.p**i)%self.p for i in range(self.s)]
    def pack(self,x):
        return sum((v%self.p)*self.p**i for i,v in enumerate(x))
    def add(self,x,y):
        return self.pack([a+b for a,b in zip(self.digits(x),self.digits(y))])
    def sub(self,x,y):
        return self.pack([a-b for a,b in zip(self.digits(x),self.digits(y))])
    def mul(self,x,y):
        A,B=self.digits(x),self.digits(y); T=[0]*(2*self.s-1)
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                T[i+j]+=a*b
        for k in reversed(range(self.s,len(T))):
            for j,b in enumerate(self.tail):
                T[k-self.s+j]-=T[k]*b
        return self.pack(T[:self.s])
    def inv(self,x):
        return next(v for v in range(1,self.q) if self.mul(x,v)==1)

def test(F,lam,all_symbols):
    a,m,d=F.add,F.mul,F.sub
    c=m(lam,F.inv(d(lam,1)))
    delta=d(c,1)
    subgroup={0}
    while True:
        H={a(x,y) for x in subgroup for y in subgroup}|{m(lam,x) for x in subgroup}|subgroup|{1}
        if H==subgroup: break
        subgroup=H
    footprint=sorted({a(u,m(v,delta)) for u in range(F.p) for v in range(F.p)})
    pool=list(range(F.q)) if all_symbols else footprint
    tested=passed=0
    decode={(x,z):y for x in range(F.q) for y in range(F.q)
            for z in [a(m(c,x),m(d(1,c),y))]}
    assert len(decode)==F.q**2
    for n in range(1,len(pool)+1):
        for mask in combinations(pool,n):
            A=set(mask)
            row=A|{a(x,1) for x in A}
            col=A|{a(x,c) for x in A}
            contains_rect=all(decode[x,z] in A for x in row for z in col)
            base=mask[0]; H={d(x,base) for x in A}
            is_affine_module=(subgroup<=H and all(a(x,y) in H for x in H for y in H)
                and all(m(lam,x) in H for x in H))
            assert contains_rect==is_affine_module
            tested+=1; passed+=int(contains_rect)
            if contains_rect and F.p%2: assert pow(-1,len(A))==-1
    # Decode the three complementary paired products, not just base-label shifts.
    pts=[(y,y,y) for y in footprint]
    pts2=[(a(y,1),y,a(y,c)) for y in footprint]
    forced={pts[0]}; front=set(forced)
    while front:
        reached=set()
        for w in front:
            for i in range(3):
                pick=pts2 if w in pts else pts
                v,=[u for u in pick if u[i]==w[i]]
                reached.add(v)
        front=reached-forced; forced|=front
    assert forced==set(pts+pts2)
    return tested,passed,len(subgroup),len(footprint)

def main():
    cases=hits=groups=0
    for f,all_sym in [(Field(2,[1,1]),True),(Field(2,[1,1,0]),True),
                      (Field(3,[1,0]),True),(Field(3,[1,2,0]),False),
                      (Field(5,[0]),True)]:
        for x in range(1,f.q): assert f.mul(x,f.inv(x))==1
        for lam in range(2,f.q):
            t,hits_here,k,h=test(f,lam,all_sym); cases+=t; hits+=hits_here;groups+=1
            if not all_sym and k>h: assert not hits_here
    def choose(n,k):return comb(n,k) if 0<=k<=n else 0
    kos=0
    for k in range(2,81):
        for m in range(k):
            a=choose(k,m)-choose(k-2,m-2)
            b=choose(k,m+1)-choose(k-2,m+1)
            D=choose(k-1,m)
            assert (k-1)*a==(k-1+m)*D
            assert (k-1)*b==(2*(k-1)-m)*D
            assert 2*min(a,b)<=3*D
            kos+=1
    print("checked",cases,"candidate supports;",hits,"accepted;",groups,"slopes.")
    print("All signed propagation graphs connected;",kos,"Koszul dimension identities verified.")
if __name__=="__main__": main()

