#!/usr/bin/env python3
"""C313: compare actual homogeneous cohomology on two free P-sets.

X=P x Q with P acting on the first factor, Y=P. The global complex
uses X with its full P x Q action. Matrices are over prime fields.
No input files or nonstandard packages. The orbit/RREF and ambient
transfer routines below adapt C312's check_on_classes.py. All comparisons
here use computed ker(d)/im(d), not preassigned cohomology actions.
Finite examples only, not a proof in arbitrary degree.
"""
import argparse
from itertools import product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def eye(n):
    return tuple(tuple(int(i==j) for j in range(n)) for i in range(n))


def mv(A,x,p):
    check(all(len(row)==len(x) for row in A),"matrix/vector dimension mismatch")
    return tuple(sum(a*b for a,b in zip(row,x))%p for row in A)


def mm(A,B,p):
    # Matrix multiplication with sparsity in A.
    if not A:
        return ()
    check(all(len(row)==len(B) for row in A),"matrix dimension mismatch")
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
    check(len(x)==len(y),"vector dimension mismatch")
    return tuple((a+b)%p for a,b in zip(x,y))


def subvec(x,y,p):
    check(len(x)==len(y),"vector dimension mismatch")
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
    def __init__(self,C,m):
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
        return out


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
            check(self.G.translate(h,rep)==word,"tuple normalization failed")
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


def pullback(source,target,F,m):
    # Vertex map target -> source. Its pullback goes source -> target.
    S,T=source.G,target.G
    check(S.P==T.P and S.p==T.p and S.d==T.d,"incompatible coefficients")
    for a,b in zip(S.Pids,T.Pids):
        check(S.acts[a]==T.acts[b],"different P actions")
        check(all(F[T.mul[b][x]]==S.mul[a][F[x]] for x in range(T.n)),
              "vertex map is not P-equivariant")
    rows=[]
    for v in target.representatives(m):
        rows.extend(source.evaluate(((1,0,tuple(F[x] for x in v)),),m))
    return tuple(rows)


def coeff_only(Y,A,m):
    # Block diagonal: Q acts on values, never on the vertices of P.
    d=Y.G.d
    return tuple((0,)*at+row+(0,)*(Y.dimension(m)-at-d)
                 for at in range(0,Y.dimension(m),d) for row in A)


def fixed_space(actions,n,p):
    return nullspace(tuple(subvec(row,e,p) for T in actions
                           for row,e in zip(T,eye(n))),n,p)


def enumerate_subspace(basis,n,p):
    return {combination(basis,c,n,p) for c in product(range(p),repeat=len(basis))}


def crossed_check(C,H):
    # Independent H^1 presentation test for both F2 cases. Enumerate
    # all candidate values at the generators, not just quotient bases.
    G=C.G
    check((G.P,G.Q,G.p)==(2,2,2),"unexpected group for crossed check")
    a,b=G.Pids[1],G.Qids[1]
    vectors=tuple(product(range(2),repeat=G.d))
    zero=(0,)*G.d
    N={v:subvec(mv(G.acts[a],v,2),v,2) for v in vectors}
    T={v:subvec(mv(G.acts[b],v,2),v,2) for v in vectors}
    pairs={(u,v) for u in vectors for v in vectors
           if N[u]==zero and T[v]==zero and N[v]==T[u]}
    principal={(N[w],T[w]) for w in vectors}
    def values(z):
        i=C.lookup[1][(0,a)]
        j=C.lookup[1][(0,b)]
        return z[i:i+G.d],z[j:j+G.d]
    for basis,expected in ((H.Z,pairs),(H.B,principal)):
        got={values(z) for z in enumerate_subspace(basis,H.N,2)}
        check(got==expected and len(got)==2**len(basis),
              "generator pairs disagree with homogeneous cochains")
    if G.d==4:
        e1,_,e3,e4=eye(4)
        check((e3,zero) in pairs and not any(u in (e4,addvec(e4,e1,2)) for u,v in pairs),
              "unexpected generator witnesses for obstruction")
    return f"crossed pairs={len(pairs)}, principal={len(principal)}"


class Comparison(Transfer):
    def __init__(self,P,Q,p,A,B,invert_coeff=False):
        super().__init__(ProductGroup(P,Q,p,A,B))
        self.X=self.P
        self.Y=Cochains(ProductGroup(P,1,p,A,eye(len(A))),True)
        self.invert_coeff=invert_coeff
        self.maps={}

    def operators(self,m):
        if m not in self.maps:
            G,X,Y,C=self.G,self.X,self.Y,self.C
            pi=tuple(s for s,t in G.elements)
            ops={"pi":(Y,X,pullback(Y,X,pi,m)),
                 "resX":(C,X,self.operator("res",m)),
                 "corX":(X,C,self.operator("cor",m))}
            for t,g in enumerate(G.Qids):
                i=tuple(G.lookup[(s,t)] for s in range(G.P))
                ops["i",t]=(X,Y,pullback(X,Y,i,m))
                ops["x",t]=(X,X,self.operator("q",m,g))
                # The negative fixture uses a different representation,
                # still commuting with P and the differential.
                h=G.inv[g] if self.invert_coeff else g
                ops["y",t]=(Y,Y,coeff_only(Y,G.acts[h],m))
            self.maps[m]=ops
        return self.maps[m]

    def chains(self,m):
        entries=0
        nxt=self.operators(m+1)
        for key,(src,dst,T) in self.operators(m).items():
            lhs=mm(dst.delta(m),T,self.p)
            rhs=mm(nxt[key][2],src.delta(m),self.p)
            check(lhs==rhs,f"chain map failed for {key} at degree {m}")
            entries+=len(lhs)*len(lhs[0])
        return entries

    def verify(self,m,expect,obstruction=False):
        p,G,X,Y,C=self.p,self.G,self.X,self.Y,self.C
        H={E:Quotient(E,m) for E in (X,Y,C)}
        n,nx,k=(len(H[E].Q) for E in (Y,X,C))
        check(nx==n and (n,k)==expect[:2],"unexpected cohomology dimensions")
        for E in H:
            check(not any(map(any,mm(E.delta(m),E.delta(m-1),p))),"d squared nonzero")
        ops=self.operators(m)
        raw={key:v[2] for key,v in ops.items()}
        A={}
        descent=0
        for key,(src,dst,op) in ops.items():
            A[key],count=self.induced(H[src],H[dst],op)
            descent+=count
        pi,i=A["pi"],A["i",0]
        check(mm(i,pi,p)==eye(n) and mm(pi,i,p)==eye(nx),"comparison not inverse on H")
        check(all(A["i",t]==i for t in range(G.Q)),"section dependence on H")
        check(all(mm(raw["i",t],raw["pi"],p)==eye(Y.dimension(m)) for t in range(G.Q)),
              "section/projection not identity on Y cochains")
        actions=tuple(A["y",t] for t in range(G.Q))
        unequal=cycles=0
        for t,y in enumerate(actions):
            x=A["x",t]
            check(mm(i,x,p)==mm(y,i,p),"section does not intertwine Q on cohomology")
            check(mm(x,pi,p)==mm(pi,y,p),"projection does not intertwine Q on cohomology")
            check(mm(raw["x",t],raw["pi"],p)==mm(raw["pi"],raw["y",t],p),
                  "projection fails to intertwine Q on cochains")
            lhs=mm(raw["i",0],raw["x",t],p)
            rhs=mm(raw["y",t],raw["i",0],p)
            check(lhs==mm(raw["y",t],raw["i",(-t)%G.Q],p),"wrong translated section")
            unequal+=lhs!=rhs
            for z in H[X].Z:
                defect=subvec(mv(lhs,z,p),mv(rhs,z,p),p)
                cycles+=any(defect)
                check(H[Y].project(defect)==(0,)*n,"cycle defect is not a boundary")
        check(unequal==G.Q-1,"missing section cochain defect")
        check(actions[0]==eye(n) and all(mm(a,b,p)==actions[(u+v)%G.Q]
                  for u,a in enumerate(actions) for v,b in enumerate(actions)),
              "coefficient action not a Q representation on H")
        res=mm(i,A["resX"],p)
        cor=mm(A["corX"],pi,p)
        # Compare the quotient composites with direct descent.
        for src,dst,T,expected in ((C,Y,mm(raw["i",0],raw["resX"],p),res),
                                   (Y,C,mm(raw["corX"],raw["pi"],p),cor)):
            direct,count=self.induced(H[src],H[dst],T)
            descent+=count
            check(direct==expected,"composition disagrees with direct descent")
        norm=zero_matrix(n,n)
        for y in actions:
            norm=matrix_add(norm,y,p)
            check(mm(y,res,p)==res,"restriction not Q-fixed")
            check(mm(cor,y,p)==cor,"corestriction not Q-coinvariant")
        check(mm(res,cor,p)==norm,"resY corY differs from norm")
        check(mm(cor,res,p)==matrix_scale(eye(k),G.Q,p),"corY resY differs from index")
        fixed=fixed_space(actions,n,p)
        image=span_basis(transpose(res),n,p)
        check((len(fixed),len(image))==expect[2:],"unexpected fixed/image dimensions")
        fixed_set=enumerate_subspace(fixed,n,p)
        image_set={mv(res,v,p) for v in product(range(p),repeat=k)}
        check(image_set<=fixed_set,"restriction image outside invariants")
        if G.Q%p:
            section=matrix_scale(cor,pow(G.Q,-1,p),p)
            check(all(mv(res,mv(section,v,p),p)==v for v in fixed_set),
                  "scaled corestriction not a lift on fixed classes")
            check(mm(section,res,p)==eye(k) and image_set==fixed_set,
                  "coprime restriction not an isomorphism onto fixed classes")
            detail=f"scaled cor lifts all {len(fixed_set)} fixed classes"
        elif obstruction:
            check(m==1 and p==2 and G.d==4,"unexpected obstruction fixture")
            # For P=C2, identify a class with the value f(0,1) mod im(P-1).
            # On homogeneous orbit representatives its coordinate is explicit.
            def local_class(v):
                z=[]
                for a,b in Y.representatives(1):
                    z.extend(v if a!=b else (0,)*4)
                return H[Y].project(tuple(z))
            e1,_,e3,e4=eye(4)
            w=local_class(e4)
            check(local_class(e1)==(0,)*n and local_class(e3)!=(0,)*n,
                  "wrong local generator classes")
            check(image_set=={(0,)*n,local_class(e3)},"wrong obstruction image")
            check(w in fixed_set-image_set,"e4 does not witness a missed fixed class")
            check(cycles>0,"missing nonzero boundary among cycle defects")
            detail="image=<[e3]>; [e4] fixed but has no lift"
        else:
            check(any(map(any,norm)) and fixed_set==image_set,
                  "swap should have nonzero norm and full fixed image")
            detail="index zero, norm nonzero; full fixed image"
        if m==1 and (G.P,G.Q,p)==(2,2,2):
            detail+="; "+crossed_check(C,H[C])
        return (f"H^{m}: X=Y={n}, global={k}, fixed={len(fixed)}, image={len(image)}; "
                f"{detail}; resY={res}, corY={cor}"),descent,unequal,cycles


def order_three(corrupt=False):
    # Unlike an involution, a three-cycle detects q vs q^-1.
    return Comparison(2,3,2,eye(3),((0,0,1),(1,0,0),(0,1,0)),corrupt)


def examples():
    yield "C3xC2/F3^2 signs",Comparison(3,2,3,eye(2),((1,0),(0,2))),2,(2,1,1,1),False
    yield "C2xC2/F2^2 swap",Comparison(2,2,2,eye(2),((0,1),(1,0))),2,(2,1,1,1),False
    yield "C2xC3/F2^3 cycle",order_three(),1,(3,1,1,1),False
    # A=1+N, B=1+T. N e2=e1; T e2=e3, T e4=e1. Other images vanish.
    # H^1(P,M)=ker N/im N is fixed. A global crossed homomorphism
    # has generator values u,v with N u=T v=0 and N v=T u.
    # If u=e4 mod e1, then N v=e1, hence v_2=1 and (T v)_3=1,
    # impossible. Conversely u=e3,v=0 realizes the other basis class.
    A=((1,1,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
    B=((1,0,0,1),(0,1,0,0),(0,1,1,0),(0,0,0,1))
    yield "C2xC2/F2^4 obstruction",Comparison(2,2,2,A,B),1,(2,2,2,1),True


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            E=order_three(True)
            E.chains(0)
            E.chains(1)
            E.verify(1,(3,1,1,1))
            print("ERROR: negative fixture unexpectedly passed")
            return 2
        chains=descent=unequal=cycles=cases=0
        for name,E,last,expect,obstruction in examples():
            for m in range(last+1):
                chains+=E.chains(m)
            for m in range(1,last+1):
                line,d,u,c=E.verify(m,expect,obstruction)
                print(f"{name}, {line}")
                descent+=d;unequal+=u;cycles+=c;cases+=1
        print(f"Positive-degree quotient comparisons {cases}; chain entries {chains}; descent checks {descent}")
        print(f"Non-intertwining section cochain pairs {unequal}; nonzero boundary defects on cycle basis {cycles}")
        print("PASS: finite homogeneous comparison and transfer examples only (not an arbitrary-degree proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
