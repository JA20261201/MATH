#!/usr/bin/env python3
"""Finite homogeneous prism and cohomology comparison checks.

Use the same P-action on X=P x Q and on Y=P. Pullbacks and
alternating prisms are actual linear operators on orbit-coordinate
cochain bases. Quotient representatives use the RREF approach from
our own companion check_classes.py/check_on_classes.py. This is
finite evidence, not a general comparison theorem.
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


class Space:
    def __init__(self,P,Q,p,A):
        self.P=P;self.Q=Q;self.p=p;self.d=len(A);self.n=P*Q
        self.vertices=tuple(product(range(P),range(Q)))
        self.index={v:i for i,v in enumerate(self.vertices)}
        acts=[eye(self.d)]
        for _ in range(P):
            acts.append(mm(acts[-1],A,p))
        check(acts[-1]==eye(self.d),"coefficient action has wrong order")
        self.acts=tuple(acts[:-1])
        check(all(mm(self.acts[i],self.acts[j],p)==self.acts[(i+j)%P]
                  for i in range(P) for j in range(P)),"coefficient action invalid")
        self.reps={};self.lookup={};self.ds={};self.normal_cache={}

    def translate(self,g,word):
        return tuple(self.index[((self.vertices[v][0]+g)%self.P,self.vertices[v][1])]
                     for v in word)

    def representatives(self,m):
        if m not in self.reps:
            reps=tuple((self.index[(0,q)],)+tail for q in range(self.Q)
                       for tail in product(range(self.n),repeat=m))
            self.reps[m]=reps
            self.lookup[m]={v:i*self.d for i,v in enumerate(reps)}
        return self.reps[m]

    def dimension(self,m):
        return self.d*len(self.representatives(m))

    def normalize(self,word):
        if word not in self.normal_cache:
            g=self.vertices[word[0]][0]
            v=self.translate(-g,word)
            check(self.translate(g,v)==word,"bad orbit normalization")
            self.normal_cache[word]=(v,g)
        return self.normal_cache[word]

    def evaluate(self,terms,m):
        # A homogeneous equivariant cochain is determined by its
        # coefficient vector at each normalized P-orbit representative.
        N=self.dimension(m)
        out=[[0]*N for _ in range(self.d)]
        for c,word in terms:
            rep,g=self.normalize(word)
            at=self.lookup[m][rep]
            for i,row in enumerate(self.acts[g]):
                for j,v in enumerate(row):
                    out[i][at+j]=(out[i][at+j]+c*v)%self.p
        return tuple(tuple(v) for v in out)

    def delta(self,m):
        if m not in self.ds:
            rows=[]
            for word in self.representatives(m+1):
                terms=tuple(((-1)**i,word[:i]+word[i+1:]) for i in range(len(word)))
                rows.extend(self.evaluate(terms,m))
            self.ds[m]=tuple(rows)
        return self.ds[m]


class Pullback:
    # A vertex map F:A -> B, with induced cochain map C(B)->C(A).
    def __init__(self,A,B,F):
        self.A=A;self.B=B;self.F=tuple(F);self.cache={}
        check(A.P==B.P and A.acts==B.acts,"incompatible coefficient systems")
        check(all(self.F[A.translate(g,(x,))[0]]==B.translate(g,(self.F[x],))[0]
                  for x in range(A.n) for g in range(A.P)),"vertex map not P-equivariant")

    def word(self,v):
        return tuple(self.F[x] for x in v)

    def matrix(self,m):
        if m not in self.cache:
            rows=[]
            for v in self.A.representatives(m):
                rows.extend(self.B.evaluate(((1,self.word(v)),),m))
            self.cache[m]=tuple(rows)
        return self.cache[m]

    def chain(self,m):
        A=self.A;B=self.B;p=A.p
        left=mm(A.delta(m),self.matrix(m),p)
        right=mm(self.matrix(m+1),B.delta(m),p)
        check(left==right,"pullback is not a chain map")
        return len(left)*len(left[0])

    def induced(self,m,source,target):
        # source: cohomology C(B), target: cohomology C(A)
        T=self.matrix(m);p=self.A.p
        for b in source.B:
            check(target.project(mv(T,b,p))==(0,)*len(target.Q),
                  "pullback of boundary has nonzero class")
        cols=tuple(target.project(mv(T,z,p)) for z in source.Q)
        matrix=tuple(tuple(c[i] for c in cols) for i in range(len(target.Q)))
        for z in source.Z:
            check(target.project(mv(T,z,p))==mv(matrix,source.project(z),p),
                  "quotient pullback inconsistent with cycle projection")
        return matrix,len(source.B)+len(source.Z)


def prism(F,G,m,missing=False):
    # Pr_m : C^m(B) -> C^(m-1)(A), with duplicated transition
    # vertex at i, F before and G after:
    # sum_i (-1)^i f(Fv0,...,Fvi,Gvi,...,Gv_{m-1}).
    check(F.A is G.A and F.B is G.B and m>=1,"invalid prism endpoints")
    rows=[]
    for v in F.A.representatives(m-1):
        terms=tuple(((-1)**i,F.word(v[:i+1])+G.word(v[i:]))
                    for i in range(m) if not (missing and i==0))
        rows.extend(F.B.evaluate(terms,m))
    return tuple(rows)


def homotopy(F,G,m,missing=False):
    A=F.A;B=F.B;p=A.p
    Hnext=prism(F,G,m+1,missing)
    right=mm(Hnext,B.delta(m),p)
    if m:
        left=mm(A.delta(m-1),prism(F,G,m,missing),p)
        actual=matrix_add(left,right,p)
    else:
        actual=right
    expected=tuple(subvec(g,f,p) for g,f in zip(G.matrix(m),F.matrix(m)))
    check(actual==expected,f"prism identity failed in degree {m}")
    return len(actual)*len(actual[0])


def setup(P,Q,p,A):
    X=Space(P,Q,p,A);Y=Space(P,1,p,A)
    pi=Pullback(X,Y,tuple(Y.index[(s,0)] for s,t in X.vertices))
    ss=tuple(Pullback(Y,X,tuple(X.index[(s,t)] for s,_ in Y.vertices))
             for t in (0,1))
    I=Pullback(X,X,tuple(range(X.n)))
    R=tuple(Pullback(X,X,tuple(s.F[pi.F[v]] for v in range(X.n))) for s in ss)
    return X,Y,pi,ss,I,R


def verify(P,Q,p,A):
    X,Y,pi,ss,I,R=setup(P,Q,p,A)
    chain=prisms=descent=unequal=cohom=0
    for m in range(3):
        for F in (pi,)+ss+R+(I,):
            chain+=F.chain(m)
        prisms+=homotopy(ss[0],ss[1],m)
        for F in R:
            prisms+=homotopy(I,F,m)
        for s,F in zip(ss,R):
            check(mm(s.matrix(m),pi.matrix(m),p)==eye(Y.dimension(m)),
                  "section pullback after projection not identity on cochains")
            check(mm(pi.matrix(m),s.matrix(m),p)==F.matrix(m),
                  "projection after section disagrees with composed vertex map")
        unequal+=ss[0].matrix(m)!=ss[1].matrix(m)
        unequal+=sum(F.matrix(m)!=I.matrix(m) for F in R)
        if m==0:
            continue
        QX=Quotient(X,m);QY=Quotient(Y,m)
        check(len(QX.Q)==len(QY.Q)==1,"expected actual nonzero H^m dimension one")
        pa,z=pi.induced(m,QY,QX);descent+=z
        cs=[]
        for s,F in zip(ss,R):
            sp,z=s.induced(m,QX,QY);descent+=z;cs.append(sp)
            rp,z=F.induced(m,QX,QX);descent+=z
            check(mm(sp,pa,p)==eye(len(QY.Q)),"section/projection quotient inverse failed")
            check(mm(pa,sp,p)==eye(len(QX.Q)),"projection/section quotient inverse failed")
            check(rp==eye(len(QX.Q)),"composed self-map not identity on quotient")
        check(cs[0]==cs[1],"two sections differ on cohomology")
        cohom+=1
        print(f"C{P} x {Q} vertices / F{p}^{X.d}, H^{m}: X={len(QX.Q)}, Y={len(QY.Q)}, projection={pa}, sections={tuple(cs)}")
    check(unequal>0,"example does not distinguish cochain maps")
    return chain,prisms,descent,unequal,cohom


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        A=((1,1,0),(0,1,0),(0,0,1))
        if args.negative_fixture:
            X,Y,pi,ss,I,R=setup(2,2,2,A)
            homotopy(ss[0],ss[1],1,missing=True)
            print("ERROR: negative fixture unexpectedly passed")
            return 2
        chain=prisms=descent=unequal=cohom=0
        for P,Q,p,A in ((2,2,2,A),(3,2,3,((1,1),(0,1)))):
            c,h,d,u,n=verify(P,Q,p,A)
            chain+=c;prisms+=h;descent+=d;unequal+=u;cohom+=n
        print(f"Full pullback chain matrix entries {chain}; full prism identity matrix entries {prisms}")
        print(f"Actual positive-degree quotient comparisons {cohom}; all nonzero; descent checks {descent}")
        print(f"Unequal cochain-map pairs {unequal}; two section maps and inverse composites equal on positive-degree quotients")
        print("PASS: finite homogeneous prism checks only (not an unbounded proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
