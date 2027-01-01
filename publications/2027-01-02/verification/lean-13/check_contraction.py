#!/usr/bin/env python3
"""Finite homogeneous group-cochain contraction replay.

The homogeneous differential is computed by deleting faces; H is
computed by inserting orbit vertices. Equivariant cochains have a
basis indexed by free subgroup-orbits of tuples and coefficient
coordinates. We compare sparse matrices of the operators on that
entire basis (not samples of individual cochains), in degrees 1..3.
This is finite evidence, not a proof for arbitrary groups/degrees.
"""
import argparse
from functools import lru_cache
from itertools import permutations, product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def ident(d):
    return tuple(tuple(int(i==j) for j in range(d)) for i in range(d))


def mm(A,B,p):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(len(A)))%p
                       for j in range(len(A))) for i in range(len(A)))


def mv(A,v,p):
    return tuple(sum(x*y for x,y in zip(r,v))%p for r in A)


def scale(A,k,p):
    return tuple(tuple(k*x%p for x in r) for r in A)


def add(A,B,p):
    return tuple(tuple((x+y)%p for x,y in zip(r,s)) for r,s in zip(A,B))


def power(A,n,p):
    v=ident(len(A))
    for _ in range(n):
        v=mm(v,A,p)
    return v


class Example:
    def __init__(self,name,mul,acts,H,origin,p):
        self.name=name;self.mul=mul;self.acts=acts;self.H=tuple(H);self.p=p
        self.n=len(mul);self.d=len(acts[0]);self.I=ident(self.d)
        self.inv=tuple(next(h for h in range(self.n) if mul[g][h]==0 and mul[h][g]==0)
                       for g in range(self.n))
        check(0 in H and all(mul[g][h] in H for g in H for h in H),"not a subgroup")
        self.T=tuple(sorted({mul[h][origin] for h in H}))
        check(len(self.T)==len(H),"orbit is not free")
        check(all(mul[h][t] in self.T for h in H for t in self.T),"orbit not invariant")
        self.zero=tuple((0,)*self.d for _ in range(self.d))
        check(any(A!=self.I for A in acts),"trivial coefficient action")
        check(acts[0]==self.I and all(mm(acts[g],acts[h],p)==acts[mul[g][h]]
                                     for g in range(self.n) for h in range(self.n)),
              "coefficient matrices not a group action")

    def translate(self,g,v):
        return tuple(self.mul[g][x] for x in v)

    @lru_cache(None)
    def normal(self,word):
        # Homogeneous cochain equivariance: f(word)=h f(rep).
        rep,h=min((self.translate(g,word),g) for g in self.H)
        return rep,self.acts[self.inv[h]]

    def evaluate_terms(self,terms):
        # Matrices on actual orbit-coordinate basis. For each input
        # orbit representative, accumulate its coefficient matrix.
        result={}
        for sign,word in terms:
            rep,A=self.normal(word)
            B=add(result.get(rep,self.zero),scale(A,sign,self.p),self.p)
            if B==self.zero:
                result.pop(rep,None)
            else:
                result[rep]=B
        return result

    def equivariance(self,terms,length):
        # One tuple per free H-orbit, then check every h-translate.
        # All coefficient coordinates are included in each matrix.
        count=0
        for word in product(range(self.n),repeat=length):
            if min(self.translate(h,word) for h in self.H)!=word:
                continue
            initial=self.evaluate_terms(terms(word))
            for h in self.H:
                actual=self.evaluate_terms(terms(self.translate(h,word)))
                expected={rep:mm(self.acts[h],A,self.p) for rep,A in initial.items()}
                check(actual==expected,"operator failed coefficient equivariance")
                count+=1
        return count

    def differential_terms(self,v):
        return tuple(((-1)**i,v[:i]+v[i+1:]) for i in range(len(v)))

    def H_terms(self,v,T):
        return tuple((1,(t,)+v) for t in T)

    def contraction(self,m,missing=False):
        T=self.T[:-1] if missing else self.T
        count=0
        for word in product(range(self.n),repeat=m+1):
            # δH: delete one of the output faces, then insert t.
            a=tuple(((-1)**i,(t,)+word[:i]+word[i+1:])
                    for i in range(len(word)) for t in T)
            # Hδ: insert t as the first vertex, then delete each face.
            b=tuple((sign,face) for t in T
                    for sign,face in self.differential_terms((t,)+word))
            actual=self.evaluate_terms(a+b)
            expected=self.evaluate_terms(((len(self.T),word),))
            check(actual==expected,
                  f"contraction identity failed: {self.name}, degree {m}, tuple {word}")
            count+=1
        if missing:
            return count,0,0,0
        heq=self.equivariance(lambda v:self.H_terms(v,T),m)
        deq=self.equivariance(self.differential_terms,m+2)
        basis_size=self.n**(m+1)//len(self.H)*self.d
        return count,heq,deq,basis_size


def cyclic_product(p,proper=False):
    elements=tuple(product(range(2),range(3)))
    locate={x:i for i,x in enumerate(elements)}
    mul=tuple(tuple(locate[((a+c)%2,(b+d)%3)] for c,d in elements)
              for a,b in elements)
    A=scale(ident(2),-1,p)
    B=((0,p-1),(1,p-1)) if p==5 else ((1,1),(0,1))
    acts=tuple(mm(power(A,a,p),power(B,b,p),p) for a,b in elements)
    H=tuple(locate[(a,0)] for a in range(2)) if proper else tuple(range(6))
    origin=locate[(0,1)] if proper else 0
    return Example("C2xC3 / C2-coset" if proper else "C2xC3 / whole group",
                   mul,acts,H,origin,p)


def symmetric_example():
    el=tuple(permutations(range(3)))
    lookup={x:i for i,x in enumerate(el)}
    mul=tuple(tuple(lookup[tuple(g[h[i]] for i in range(3))] for h in el) for g in el)
    acts=tuple(tuple(tuple(int(i==g[j]) for j in range(3)) for i in range(3)) for g in el)
    H=tuple(lookup[g] for g in ((0,1,2),(1,2,0),(2,0,1)))
    origin=lookup[(1,0,2)]
    return Example("S3 / C3-coset",mul,acts,H,origin,2)


def torsion_witness(E):
    # Degree-one cocycle f=δu for u(g)=g·a. This is a genuine
    # nonzero cocycle even though H^1 vanishes in characteristic
    # prime to the group order. Its RHS |T|f is nonzero.
    a=(1,0)
    def u(g):
        return mv(E.acts[g],a,E.p)
    def f(v):
        return tuple((y-x)%E.p for x,y in zip(u(v[0]),u(v[1])))
    def sumv(terms):
        z=[0]*E.d
        for c,v in terms:
            z=[(x+c*y)%E.p for x,y in zip(z,v)]
        return tuple(z)
    nonzero=0;tests=0
    check(E.n%E.p!=0 and len(E.T)%E.p!=0,"vacuous torsion witness")
    for word in product(range(E.n),repeat=3):
        check(sumv((s,f(face)) for s,face in E.differential_terms(word))==(0,)*E.d,
              "explicit degree-one cochain not a cocycle")
        tests+=1
    for word in product(range(E.n),repeat=2):
        lhs=sumv(((-1)**i,f((t,)+word[:i]+word[i+1:]))
                 for i in range(2) for t in E.T)
        rhs=tuple(len(E.T)*x%E.p for x in f(word))
        check(lhs==rhs,"explicit torsion cocycle contraction failed")
        nonzero+=rhs!=(0,)*E.d
        tests+=1
    check(nonzero>0,"explicit cocycle had zero RHS everywhere")
    return tests,nonzero


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            cyclic_product(5).contraction(1,missing=True)
            print("ERROR: negative fixture unexpectedly passed")
            return 2
        basis=identities=heq=deq=0
        examples=(cyclic_product(5),cyclic_product(3,True),symmetric_example())
        for E in examples:
            b=i=h=d=0
            for m in (1,2,3):
                t,u,v,w=E.contraction(m)
                i+=t;h+=u;d+=v;b+=w
            basis+=b;identities+=i;heq+=h;deq+=d
            print(f"{E.name}, F{E.p}^{E.d}, |T|={len(E.T)}: basis {b}; contraction tuples {i}; H equivariance {h}; delta equivariance {d}")
            E.normal.cache_clear()
        t,n=torsion_witness(examples[0])
        print(f"Total basis cochains {basis}; contraction tuples {identities}; H equivariance {heq}; delta equivariance {deq}")
        print(f"Nonzero torsion-coefficient cocycle: {t} direct checks; nonzero |T|f tuples {n}")
        print("PASS: finite homogeneous-cochain checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
