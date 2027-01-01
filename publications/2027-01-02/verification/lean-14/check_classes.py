#!/usr/bin/env python3
"""Finite homogeneous-cochain quotients with actual representatives.

Construct equivariant homogeneous cochain matrices from face deletion,
then compute kernels, coboundaries, and quotient representatives by
finite-field RREF. No quotient projection is assumed. The contraction
operator is also built by actual insertion of group vertices.
This checks bounded examples, not the general group-cohomology theorem.
"""
import argparse
from itertools import product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def eye(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def mv(A,x,p):
    return tuple(sum(a*b for a,b in zip(row,x))%p for row in A)


def mm(A,B,p):
    # Matrix multiplication with sparsity in A.
    if not A:
        return ()
    n=len(B[0]) if B else 0
    out=[]
    for row in A:
        z=[0]*n
        for c,v in zip(row,B):
            if c:
                for j,w in enumerate(v):
                    z[j]=(z[j]+c*w)%p
        out.append(tuple(z))
    return tuple(out)


def addvec(x,y,p):
    return tuple((a+b)%p for a,b in zip(x,y))


def subvec(x,y,p):
    return tuple((a-b)%p for a,b in zip(x,y))


def scalevec(x,c,p):
    return tuple(a*c%p for a in x)


def rref(rows,n,p):
    A=[list(v) for v in rows]
    at=0;piv=[]
    for j in range(n):
        i=next((i for i in range(at,len(A)) if A[i][j]%p),None)
        if i is None:
            continue
        A[at],A[i]=A[i],A[at]
        c=pow(A[at][j]%p,-1,p)
        A[at]=[v*c%p for v in A[at]]
        for i,row in enumerate(A):
            if i!=at and row[j]:
                c=row[j]
                A[i]=[(x-c*y)%p for x,y in zip(row,A[at])]
        piv.append(j);at+=1
        if at==len(A):
            break
    return tuple(tuple(v) for v in A[:at]),tuple(piv)


def nullspace(rows,n,p):
    R,piv=rref(rows,n,p)
    out=[]
    for j in range(n):
        if j not in piv:
            v=[0]*n;v[j]=1
            for i,k in enumerate(piv):
                v[k]=-R[i][j]%p
            out.append(tuple(v))
    return tuple(out)


def transpose(A):
    return tuple(zip(*A))


def span_basis(rows,n,p):
    return rref(rows,n,p)[0]


def inverse(A,p):
    n=len(A)
    if not n:
        return ()
    I=eye(n)
    R,piv=rref(tuple(v+w for v,w in zip(A,I)),n,p)
    check(len(piv)==n and tuple(v[:n] for v in R)==I,"singular quotient coordinate matrix")
    return tuple(v[n:] for v in R)


def combination(basis,coords,N,p):
    out=(0,)*N
    for b,c in zip(basis,coords):
        if c:
            out=addvec(out,scalevec(b,c,p),p)
    return out


class Homogeneous:
    def __init__(self,n,p,A):
        self.n=n;self.p=p;self.d=len(A)
        acts=[eye(self.d)]
        for _ in range(n):
            acts.append(mm(acts[-1],A,p))
        check(acts[-1]==eye(self.d),"generator action has wrong order")
        self.acts=tuple(acts[:-1])
        check(all(mm(self.acts[i],self.acts[j],p)==self.acts[(i+j)%n]
                  for i in range(n) for j in range(n)),"coefficient action invalid")
        self.cacheD={};self.cacheH={}

    def dimension(self,m):
        return self.d*self.n**m

    def index(self,tail):
        num=0
        for v in tail:
            num=num*self.n+v
        return self.d*num

    def evaluation(self,terms,m):
        # f is stored at normalized tuples (0,tail). Its value at an
        # arbitrary tuple is the translate by the first vertex.
        N=self.dimension(m)
        out=[[0]*N for _ in range(self.d)]
        for c,word in terms:
            first=word[0]
            at=self.index(tuple((v-first)%self.n for v in word[1:]))
            A=self.acts[first]
            for i,row in enumerate(A):
                for j,x in enumerate(row):
                    out[i][at+j]=(out[i][at+j]+c*x)%self.p
        return tuple(tuple(v) for v in out)

    def delta(self,m):
        if m not in self.cacheD:
            rows=[]
            for tail in product(range(self.n),repeat=m+1):
                word=(0,)+tail
                terms=tuple(((-1)**i,word[:i]+word[i+1:]) for i in range(len(word)))
                rows.extend(self.evaluation(terms,m))
            self.cacheD[m]=tuple(rows)
        return self.cacheD[m]

    def H(self,m):
        check(m>=1,"H requires positive degree")
        if m not in self.cacheH:
            rows=[]
            for tail in product(range(self.n),repeat=m-1):
                word=(0,)+tail
                rows.extend(self.evaluation(tuple((1,(t,)+word) for t in range(self.n)),m))
            self.cacheH[m]=tuple(rows)
        return self.cacheH[m]

    def contraction(self,m):
        N=self.dimension(m)
        left=mm(self.delta(m-1),self.H(m),self.p)
        right=mm(self.H(m+1),self.delta(m),self.p)
        check(len(left)==len(right)==N,"operator shape mismatch")
        check(all(addvec(x,y,self.p)==scalevec(z,self.n,self.p)
                  for x,y,z in zip(left,right,eye(N))),"cochain contraction matrix failed")
        return N*N


class Quotient:
    def __init__(self,C,m,corrupt=False):
        p,N=C.p,C.dimension(m)
        self.p=p;self.N=N
        delta=C.delta(m);previous=C.delta(m-1)
        boundaries=transpose(previous)
        self.Z=nullspace(delta,N,p)
        self.B=span_basis(boundaries,N,p)
        check(all(mv(delta,b,p)==(0,)*len(delta) for b in self.B),"boundary is not a cocycle")
        check(all(mv(delta,z,p)==(0,)*len(delta) for z in self.Z),"kernel vector not a cocycle")
        base=list(self.B)
        Q=[]
        # Extend the actual boundary basis to an actual kernel basis.
        for z in self.Z:
            if len(span_basis(tuple(base)+(z,),N,p))>len(base):
                base.append(z);Q.append(z)
        self.Q=tuple(Q)
        self.basis=tuple(base)
        check(len(self.basis)==len(self.Z),"boundary/quotient representatives do not span kernel")
        _,piv=rref(self.basis,N,p)
        self.piv=piv
        self.inv=inverse(tuple(tuple(v[j] for v in self.basis) for j in piv),p)
        self.corrupt=corrupt

    def coordinates(self,z):
        if not self.basis:
            check(z==(0,)*self.N,"nonzero cycle in zero-dimensional kernel")
            return ()
        coords=mv(self.inv,tuple(z[j] for j in self.piv),self.p)
        check(combination(self.basis,coords,self.N,self.p)==z,"projection input outside kernel")
        return coords

    def project(self,z):
        coords=self.coordinates(z)
        out=coords[len(self.B):]
        if self.corrupt and out:
            out=((out[0]+1)%self.p,)+out[1:]
        return out

    def lift(self,c):
        return combination(self.Q,c,self.N,self.p)

    def verify(self,expected):
        p,N=self.p,self.N
        check(len(self.Q)==expected,"unexpected positive-degree cohomology dimension")
        zero=(0,)*len(self.Q)
        for b in self.B:
            check(self.project(b)==zero,"projection of a boundary is nonzero")
        count=0
        # Every quotient coordinate, no arbitrary choice of section.
        for c in product(range(p),repeat=len(self.Q)):
            z=self.lift(c)
            check(self.project(z)==c,"representative projection does not recover class")
            count+=1
            for b in self.B:
                check(self.project(addvec(z,b,p))==c,"adding a boundary changes class")
                count+=1
        # Every basis cycle and its scaled/translated versions.
        for z in self.Z:
            v=self.project(z)
            rep=self.lift(v)
            diff=subvec(z,rep,p)
            check(diff==combination(self.B,self.coordinates(diff)[:len(self.B)],N,p),
                  "cycle minus representative is not a boundary")
            count+=1
            for t in range(p):
                check(self.project(scalevec(z,t,p))==scalevec(v,t,p),"projection not linear under scaling")
                count+=1
            for b in self.B:
                check(self.project(addvec(z,b,p))==v,"boundary translation mismatch")
                count+=1
        # Actual linearity of projection on kernel basis pairs.
        for i,z in enumerate(self.Z):
            for w in self.Z[i:]:
                check(self.project(addvec(z,w,p))==addvec(self.project(z),self.project(w),p),
                      "quotient projection not additive")
                count+=1
        return count


def examples():
    # n, coefficient characteristic, generator matrix, expected H^1,H^2,H^3
    yield "C2/trivial F2",Homogeneous(2,2,((1,),)),(1,1,1)
    yield "C2/Jordan+trivial F2^3",Homogeneous(2,2,((1,1,0),(0,1,0),(0,0,1))),(1,1,1)
    yield "C2/sign F3",Homogeneous(2,3,((2,),)),(0,0,0)
    yield "C2/trivial F3",Homogeneous(2,3,((1,),)),(0,0,0)
    yield "C3/trivial F3",Homogeneous(3,3,((1,),)),(1,1,1)
    yield "C3/Jordan F3^2",Homogeneous(3,3,((1,1),(0,1))),(1,1,1)
    yield "C3/irreducible F2^2",Homogeneous(3,2,((0,1),(1,1))),(0,0,0)
    yield "C3/trivial F2",Homogeneous(3,2,((1,),)),(0,0,0)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            Q=Quotient(Homogeneous(2,2,((1,1,0),(0,1,0),(0,0,1))),1,True)
            Q.verify(1)
            print("ERROR: negative fixture unexpectedly passed")
            return 2
        degrees=classes=projections=contractions=dsquared=0
        for name,C,expected in examples():
            dimensions=[]
            for m in range(1,4):
                A=C.delta(m-1);B=C.delta(m)
                composition=mm(B,A,C.p)
                check(all(all(v==0 for v in row) for row in composition),"d squared nonzero")
                dsquared+=len(composition)*len(composition[0])
                Q=Quotient(C,m)
                projections+=Q.verify(expected[m-1])
                contractions+=C.contraction(m)
                degrees+=1;classes+=bool(Q.Q)
                dimensions.append((len(Q.Z),len(Q.B),len(Q.Q)))
            print(f"{name}: (cycles,boundaries,H^m) dimensions {dimensions}")
        print(f"Degree quotients {degrees}; nonzero cohomology {classes}; projection checks {projections}")
        print(f"Zero d^2 matrix entries {dsquared}; contraction matrix entries {contractions}")
        print("PASS: finite actual quotient checks only (not arbitrary degree proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
