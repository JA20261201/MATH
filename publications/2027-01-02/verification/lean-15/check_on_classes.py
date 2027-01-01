#!/usr/bin/env python3
"""Finite restriction/corestriction on actual homogeneous H^m quotients.

Both local P-equivariant and global (P x Q)-equivariant cochains use
the SAME free ambient vertex set X=P x Q. Orbit-coordinate matrices
come from face deletion and literal Q-translation. RREF quotient
representatives are adapted from our companion check_classes.py.
This is finite degree-one/two/three evidence, not an arbitrary-degree theorem.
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

def zero_matrix(r,c):
    return tuple((0,)*c for _ in range(r))


def matrix_add(A,B,p):
    return tuple(addvec(x,y,p) for x,y in zip(A,B))


def matrix_scale(A,k,p):
    return tuple(scalevec(x,k,p) for x in A)


class ProductGroup:
    def __init__(self,P,Q,p,A,B):
        self.P=P;self.Q=Q;self.p=p;self.d=len(A)
        self.elements=tuple(product(range(P),range(Q)))
        self.lookup={v:i for i,v in enumerate(self.elements)}
        self.n=len(self.elements)
        self.mul=tuple(tuple(self.lookup[((s+u)%P,(t+v)%Q)]
                             for u,v in self.elements) for s,t in self.elements)
        self.inv=tuple(self.lookup[((-s)%P,(-t)%Q)] for s,t in self.elements)
        self.Pids=tuple(self.lookup[(s,0)] for s in range(P))
        self.Qids=tuple(self.lookup[(0,t)] for t in range(Q))
        def powers(A,o):
            out=[eye(self.d)]
            for _ in range(o):
                out.append(mm(out[-1],A,p))
            check(out[-1]==eye(self.d),"coefficient action wrong order")
            return out
        PA,QA=powers(A,P),powers(B,Q)
        self.acts=tuple(mm(PA[s],QA[t],p) for s,t in self.elements)
        check(all(mm(self.acts[g],self.acts[h],p)==self.acts[self.mul[g][h]]
                  for g in range(self.n) for h in range(self.n)),
              "coefficient action is not a representation")

    def translate(self,g,word):
        return tuple(self.mul[g][x] for x in word)


class Cochains:
    def __init__(self,G,local):
        self.G=G;self.local=local;self.p=G.p
        self.H=G.Pids if local else tuple(range(G.n))
        self.reps={};self.lookup={};self.ds={}
        self.normal_cache={}

    def representatives(self,m):
        if m not in self.reps:
            # Normalize the P part of the first vertex locally;
            # normalize the entire first vertex globally.
            firsts=self.G.Qids if self.local else (0,)
            reps=tuple((x,)+tail for x in firsts
                       for tail in product(range(self.G.n),repeat=m))
            self.reps[m]=reps
            self.lookup[m]={v:i*self.G.d for i,v in enumerate(reps)}
        return self.reps[m]

    def dimension(self,m):
        return len(self.representatives(m))*self.G.d

    def normalize(self,word):
        if word not in self.normal_cache:
            G=self.G
            s,t=G.elements[word[0]]
            h=G.lookup[(s,0 if self.local else t)]
            rep=G.translate(G.inv[h],word)
            check(self.G.mul[h][rep[0]]==word[0],"tuple normalization failed")
            self.normal_cache[word]=(rep,h)
        return self.normal_cache[word]

    def evaluate(self,terms,m):
        # Terms are (integer weight, external G action, argument tuple).
        # f(tuple) is transformed from its normalized H-orbit value.
        G=self.G;N=self.dimension(m);d=G.d
        out=[[0]*N for _ in range(d)]
        for weight,g,word in terms:
            rep,h=self.normalize(word)
            at=self.lookup[m][rep]
            A=G.acts[G.mul[g][h]]
            for i,row in enumerate(A):
                for j,x in enumerate(row):
                    out[i][at+j]=(out[i][at+j]+weight*x)%G.p
        return tuple(tuple(v) for v in out)

    def delta(self,m):
        if m not in self.ds:
            rows=[]
            for word in self.representatives(m+1):
                terms=tuple(((-1)**i,0,word[:i]+word[i+1:]) for i in range(len(word)))
                rows.extend(self.evaluate(terms,m))
            self.ds[m]=tuple(rows)
        return self.ds[m]


class Transfer:
    def __init__(self,G):
        self.G=G;self.P=Cochains(G,True);self.C=Cochains(G,False)
        self.p=G.p;self.cache={}

    def operator(self,kind,m,q=None):
        key=(kind,m,q)
        if key in self.cache:
            return self.cache[key]
        G=self.G
        rows=[]
        if kind=="res":
            # Global cochain evaluated at every local orbit representative.
            for v in self.P.representatives(m):
                rows.extend(self.C.evaluate(((1,0,v),),m))
        elif kind=="cor":
            # Sum of all Q translates evaluated on global reps.
            for v in self.C.representatives(m):
                rows.extend(self.P.evaluate(tuple((1,g,G.translate(G.inv[g],v))
                                                  for g in G.Qids),m))
        elif kind=="q":
            for v in self.P.representatives(m):
                rows.extend(self.P.evaluate(((1,q,G.translate(G.inv[q],v)),),m))
        else:
            raise ValueError("unknown cochain operator")
        self.cache[key]=tuple(rows)
        return self.cache[key]

    def induced(self,source,target,op):
        # Construct quotient matrix by actual lifts/project on kernel.
        # Verify descent on every boundary basis vector and every
        # kernel basis vector, independently of the chosen reps.
        p=self.p
        for b in source.B:
            image=mv(op,b,p)
            check(target.project(image)==(0,)*len(target.Q),
                  "operator does not descend: boundary has nonzero class")
        cols=tuple(target.project(mv(op,q,p)) for q in source.Q)
        matrix=tuple(tuple(col[i] for col in cols) for i in range(len(target.Q)))
        for z in source.Z:
            got=target.project(mv(op,z,p))
            expected=mv(matrix,source.project(z),p)
            check(got==expected,"induced quotient matrix disagrees with actual cycles")
        return matrix,len(source.B)+len(source.Z)

    def check_chain(self,m):
        p=self.p;ops=(("res",None,self.C,self.P),("cor",None,self.P,self.C))
        ops+=tuple(("q",g,self.P,self.P) for g in self.G.Qids)
        count=0
        for kind,q,S,T in ops:
            left=mm(T.delta(m),self.operator(kind,m,q),p)
            right=mm(self.operator(kind,m+1,q),S.delta(m),p)
            check(left==right,"actual cochain operator not a chain map")
            count+=len(left)*len(left[0])
        return count

    def verify(self,m,expect,wrong_norm=False):
        p=self.p;G=self.G
        P=Quotient(self.P,m);C=Quotient(self.C,m)
        check((len(P.Q),len(C.Q))==expect,"unexpected local/global H^m dimensions")
        res,r=self.induced(C,P,self.operator("res",m))
        cor,s=self.induced(P,C,self.operator("cor",m))
        qops=[];descent=r+s
        for g in G.Qids:
            qop,z=self.induced(P,P,self.operator("q",m,g))
            qops.append(qop);descent+=z
        norm=zero_matrix(len(P.Q),len(P.Q))
        for A in qops:
            norm=matrix_add(norm,A,p)
        # Compute the norm on cochains independently and descend it.
        raw=zero_matrix(self.P.dimension(m),self.P.dimension(m))
        for g in G.Qids:
            raw=matrix_add(raw,self.operator("q",m,g),p)
        norm2,z=self.induced(P,P,raw)
        descent+=z
        check(norm2==norm,"quotient norm differs from descended sum")
        if wrong_norm:
            norm=matrix_scale(eye(len(P.Q)),G.Q,p)
        check(mm(res,cor,p)==norm,"res cor is not the actual quotient norm")
        check(mm(cor,res,p)==matrix_scale(eye(len(C.Q)),G.Q,p),
              "cor res is not index on actual quotient")
        # Independent invariant-image check with actual Q matrices.
        for A in qops:
            check(mm(A,res,p)==res,"restriction class not Q-invariant")
        # Cochain-level formulas hold on this common ambient model.
        check(mm(self.operator("res",m),self.operator("cor",m),p)==raw,
              "res cor cochain identity failed")
        idx=matrix_scale(eye(self.C.dimension(m)),G.Q,p)
        check(mm(self.operator("cor",m),self.operator("res",m),p)==idx,
              "cor res cochain identity failed")
        # Also explicitly check d^2 at the two quotients.
        for E in (self.P,self.C):
            d2=mm(E.delta(m),E.delta(m-1),p)
            check(all(not any(row) for row in d2),"d squared nonzero")
        nonzero_norm=any(any(row) for row in norm)
        check(nonzero_norm,"example lacks nonzero local norm")
        return len(P.Q),len(C.Q),res,cor,norm,descent


def examples():
    # Dividing characteristic for BOTH factors. P acts trivially;
    # Q swap is nonsemisimple over F2. The norm I+swap is nonzero
    # though the index is zero. Shapiro yields a nonzero global class.
    yield "C2xC2/F2^2 swap",Transfer(ProductGroup(2,2,2,eye(2),((0,1),(1,0)))),(2,1)
    # Coprime Sylows: Q acts by signs, the first line survives.
    yield "C3xC2/F3^2 signs",Transfer(ProductGroup(3,2,3,eye(2),((1,0),(0,2)))),(2,1)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            _,E,expect=next(examples())
            E.verify(1,expect,wrong_norm=True)
            print("ERROR: negative fixture unexpectedly passed")
            return 2
        degrees=descent=chains=nonzero=0
        for name,E,expect in examples():
            # Chain equations in degree 0 are needed for boundaries;
            # positive degrees for cycles and descent.
            last=3 if E.G.n==4 else 2
            for m in range(last+1):
                chains+=E.check_chain(m)
            for m in range(1,last+1):
                lp,gp,res,cor,norm,z=E.verify(m,expect)
                degrees+=1;descent+=z;nonzero+=lp>0 and gp>0
                print(f"{name}, H^{m}: local {lp}, global {gp}; res={res}, cor={cor}, norm={norm}")
        print(f"Actual local/global quotient comparisons {degrees}; both nonzero {nonzero}; cycle/boundary descent checks {descent}")
        print(f"Chain map matrix entries {chains}")
        print("PASS: finite homogeneous quotient transfer checks only (not arbitrary degree proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
