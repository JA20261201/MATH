#!/usr/bin/env python3
"""Exact finite H^1 restriction/corestriction checks for P x Q.

Cocycles are enumerated by generator values subject to the power and
commuting-generator identities, and then verified on every pair of
group elements. Classes are computed as explicit cosets of the
coboundary group, not identified via any transfer theorem.

This checks real degree-one examples of the cohomological input to
HexagonV1.tex, Lemma lem:assembly. It does not prove the arbitrary
degree transfer theorem or the relative Postnikov argument.
"""
import argparse
from itertools import product


def check(ok,message):
    if not ok:
        raise ValueError(message)


def ident(d):
    return tuple(tuple(int(i==j) for j in range(d)) for i in range(d))


def matmul(A,B,p):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(len(A)))%p
                       for j in range(len(A))) for i in range(len(A)))


def matvec(A,v,p):
    return tuple(sum(x*y for x,y in zip(row,v))%p for row in A)


class Module:
    def __init__(self,p,d):
        self.p=p;self.d=d
        self.vectors=tuple(product(range(p),repeat=d))
        self.lookup={v:i for i,v in enumerate(self.vectors)}
        self.size=len(self.vectors)
        self.add_table=tuple(tuple(self.lookup[tuple((x+y)%p for x,y in zip(v,w))]
                                  for w in self.vectors) for v in self.vectors)
        self.neg_table=tuple(self.lookup[tuple(-x%p for x in v)] for v in self.vectors)

    def add(self,x,y):
        return self.add_table[x][y]

    def sub(self,x,y):
        return self.add(x,self.neg_table[y])

    def sum(self,xs):
        a=0
        for x in xs:
            a=self.add(a,x)
        return a

    def scale(self,x,k):
        return self.lookup[tuple(k*v%self.p for v in self.vectors[x])]

    def action(self,A):
        return tuple(self.lookup[matvec(A,v,self.p)] for v in self.vectors)


class Group:
    def __init__(self,M,orders,matrices):
        self.M=M;self.orders=orders;self.matrices=matrices
        self.elements=tuple(product(*(range(o) for o in orders)))
        self.lookup={v:i for i,v in enumerate(self.elements)}
        self.size=len(self.elements)
        self.identity=0
        self.gens=tuple(self.lookup[tuple(int(i==j) for i in range(len(orders)))]
                        for j in range(len(orders)))
        self.mul=tuple(tuple(self.lookup[tuple((x+y)%o for x,y,o in zip(v,w,orders))]
                             for w in self.elements) for v in self.elements)
        powers=[]
        I=ident(M.d)
        for o,A in zip(orders,matrices):
            ps=[I]
            for _ in range(o):
                ps.append(matmul(ps[-1],A,M.p))
            check(ps[-1]==I,"generator action has wrong order")
            powers.append(ps)
        for i,A in enumerate(matrices):
            for B in matrices[i+1:]:
                check(matmul(A,B,M.p)==matmul(B,A,M.p),"actions do not commute")
        acts=[]
        for g in self.elements:
            A=I
            for ps,k in zip(powers,g):
                A=matmul(A,ps[k],M.p)
            acts.append(M.action(A))
        self.act=tuple(acts)
        # Check the actual coefficient action against group multiplication.
        for g in range(self.size):
            for h in range(self.size):
                gh=self.mul[g][h]
                check(all(self.act[g][self.act[h][v]]==self.act[gh][v]
                          for v in range(M.size)),"coefficient action not a representation")
        self.Z=None;self.B=None;self.class_of=None;self.classes=None

    def is_cocycle(self,c):
        M=self.M
        return c[0]==0 and all(c[self.mul[g][h]]==M.add(c[g],self.act[g][c[h]])
                             for g in range(self.size) for h in range(self.size))

    def enumerate_h1(self):
        M=self.M
        allowed=[]
        # A cocycle is uniquely determined by its generator values.
        # Power relation is necessary: c(g_i^order)=0.
        for g,o in zip(self.gens,self.orders):
            powers=[0]
            for _ in range(o):
                powers.append(self.mul[powers[-1]][g])
            allowed.append(tuple(a for a in range(M.size)
                                 if M.sum(self.act[k][a] for k in powers[:-1])==0))
        Z=set()
        tested=0
        for vals in product(*allowed):
            tested+=1
            if any(M.add(vals[i],self.act[g][vals[j]])!=
                   M.add(vals[j],self.act[h][vals[i]])
                   for i,g in enumerate(self.gens)
                   for j,h in enumerate(self.gens) if i<j):
                continue
            c=[]
            for element in self.elements:
                v=0;at=0
                for g,a,k in zip(self.gens,vals,element):
                    for _ in range(k):
                        v=M.add(v,self.act[at][a])
                        at=self.mul[at][g]
                c.append(v)
            c=tuple(c)
            check(self.is_cocycle(c),"candidate generator values not a cocycle")
            check(all(c[g]==a for g,a in zip(self.gens,vals)),"wrong generator recovery")
            Z.add(c)
        B={tuple(M.sub(self.act[g][v],v) for g in range(self.size))
           for v in range(M.size)}
        check(B<=Z,"coboundary not cocycle")
        class_of={}
        for c in sorted(Z):
            if c in class_of:
                continue
            coset={tuple(M.add(x,y) for x,y in zip(c,b)) for b in B}
            check(len(coset)==len(B) and coset<=Z,"invalid coboundary coset")
            check(not set(class_of)&coset,"overlapping distinct cohomology cosets")
            rep=min(coset)
            for v in coset:
                class_of[v]=rep
        check(set(class_of)==Z,"cohomology quotient incomplete")
        self.Z=tuple(sorted(Z));self.B=tuple(sorted(B));self.class_of=class_of
        self.classes=tuple(sorted(set(class_of.values())))
        return tested

    def cls(self,c):
        check(c in self.class_of,"class requested for non-cocycle")
        return self.class_of[c]

    def zero_class(self):
        return self.cls((0,)*self.size)


class ProductTransfer:
    def __init__(self,M,porders,qorders,Pmat,Qmat):
        self.M=M
        self.P=Group(M,porders,Pmat)
        self.Q=Group(M,qorders,Qmat)
        self.G=Group(M,porders+qorders,Pmat+Qmat)
        self.cut=len(porders)
        self.pemb=tuple(self.G.lookup[v+(0,)*len(qorders)] for v in self.P.elements)
        self.qemb=tuple(self.G.lookup[(0,)*len(porders)+v] for v in self.Q.elements)
        self.tested=sum(H.enumerate_h1() for H in (self.P,self.Q,self.G))

    def resP(self,c):
        return tuple(c[g] for g in self.pemb)

    def resQ(self,c):
        return tuple(c[g] for g in self.qemb)

    def qaction(self,c,q):
        return tuple(self.Q.act[q][x] for x in c)

    def norm(self,c):
        return tuple(self.M.sum(self.Q.act[q][v] for q in range(self.Q.size)) for v in c)

    def cor(self,c,missing=False):
        # Left coset representatives r_v=(0,v). For g and r_v,
        # compute g r_v = r_w p directly from group multiplication.
        # Transfer term r_w*c(p) uses r_w's actual module action.
        result=[]
        reps=self.qemb[:-1] if missing else self.qemb
        for g in range(self.G.size):
            terms=[]
            for r_v in reps:
                gr=self.G.elements[self.G.mul[g][r_v]]
                p=self.P.lookup[gr[:self.cut]]
                w=self.Q.lookup[gr[self.cut:]]
                check(self.G.mul[self.qemb[w]][self.pemb[p]]==self.G.lookup[gr],
                      "coset decomposition failed")
                terms.append(self.G.act[self.qemb[w]][c[p]])
            result.append(self.M.sum(terms))
        return tuple(result)

    def verify(self):
        P,Q,G,M=self.P,self.Q,self.G,self.M
        check(len(Q.classes)==1,"cross-prime H1(Q;F_p module) not zero")
        inv={c for c in P.classes if all(P.cls(self.qaction(c,q))==c
                                        for q in range(Q.size))}
        res_classes={P.cls(self.resP(c)) for c in G.classes}
        check(res_classes==inv and len(G.classes)==len(inv),
              "restriction is not an isomorphism onto invariant classes")
        nonzero_transfer=noninvariant_rep=0
        # Work on every local cocycle, not just a class representative.
        cor_class={}
        for c in P.Z:
            cor=self.cor(c)
            check(G.is_cocycle(cor),"transfer did not give a cocycle")
            direct=tuple(self.M.sum(self.Q.act[q][c[self.P.lookup[g[:self.cut]]]]
                                    for q in range(Q.size)) for g in G.elements)
            check(cor==direct,"coset transfer differs from closed formula")
            check(self.resP(cor)==self.norm(c),"res cor not norm on cocycles")
            cl=P.cls(c);out=G.cls(cor)
            check(cl not in cor_class or cor_class[cl]==out,"transfer not well-defined modulo coboundaries")
            cor_class[cl]=out
            if cl in inv and any(self.qaction(c,q)!=c for q in range(Q.size)):
                noninvariant_rep+=1
            if cl!=P.zero_class() and out!=G.zero_class():
                nonzero_transfer+=1
            # Explicit average of an invariant class has same class
            # and is invariant already as a cochain.
            if cl in inv:
                inverse=pow(Q.size,-1,M.p)
                avg=tuple(M.scale(v,inverse) for v in self.norm(c))
                check(P.cls(avg)==cl and all(self.qaction(avg,q)==avg for q in range(Q.size)),
                      "invariant class average failed")
        check(cor_class[P.zero_class()]==G.zero_class(),"transfer of coboundary nonzero")
        res_class={}
        cochain_diff=0
        for c in G.Z:
            local=self.resP(c)
            cl=G.cls(c);out=P.cls(local)
            check(cl not in res_class or res_class[cl]==out,"restriction not well-defined modulo coboundaries")
            res_class[cl]=out
            check(out in inv,"restriction image not Q-invariant")
            check(Q.cls(self.resQ(c))==Q.zero_class(),"cross-prime restriction nonzero")
            direct=self.cor(local)
            multiple=tuple(M.scale(v,Q.size) for v in c)
            check(G.cls(direct)==G.cls(multiple),"cor res not index on cohomology")
            cochain_diff+=direct!=multiple
        check(res_class[G.zero_class()]==P.zero_class(),"restriction of coboundary nonzero")
        check(nonzero_transfer>0 and noninvariant_rep>0 and len(inv)<len(P.classes),
              "example lacks nonzero transfer, noninvariant representative, or noninvariant class")
        return (len(P.Z),len(P.B),len(P.classes),len(inv),len(G.Z),len(G.B),len(G.classes),
                len(Q.Z),self.tested,nonzero_transfer,noninvariant_rep,cochain_diff)


def examples():
    # P=C3: Jordan block with nontrivial B^1, Q=C2 acts by -1
    # on that block and +1 on the third coordinate.
    M=Module(3,3)
    A=((1,1,0),(0,1,0),(0,0,1))
    B=((2,0,0),(0,2,0),(0,0,1))
    yield "C3 x C2, F3^3",ProductTransfer(M,(3,),(2,),(A,),(B,))
    # P=C3^2, second generator acts trivially. Noncyclic Sylow.
    yield "C3^2 x C2, F3^3",ProductTransfer(M,(3,3),(2,),(A,ident(3)),(B,))
    # Characteristic 2: Q mixes two length-two P-Jordan blocks,
    # fixes one trivial line, and acts irreducibly on a further
    # P-trivial plane. The Jordan blocks supply nontrivial B^1;
    # the line/plane supply invariant/noninvariant H^1 classes.
    M=Module(2,7)
    A5=((1,1,0,0,0),(0,1,0,0,0),(0,0,1,1,0),(0,0,0,1,0),(0,0,0,0,1))
    B5=((0,0,1,0,0),(0,0,0,1,0),(1,0,1,0,0),(0,1,0,1,0),(0,0,0,0,1))
    A=tuple(tuple(A5[i][j] if i<5 and j<5 else int(i==j)
                  for j in range(7)) for i in range(7))
    B=tuple(tuple(B5[i][j] if i<5 and j<5 else
                  ((0,1),(1,1))[i-5][j-5] if i>=5 and j>=5 else 0
                  for j in range(7)) for i in range(7))
    yield "C2 x C3, F2^7",ProductTransfer(M,(2,),(3,),(A,),(B,))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-fixture",action="store_true")
    args=parser.parse_args()
    try:
        if args.negative_fixture:
            _,E=next(examples())
            c=next(c for c in E.P.Z if E.G.cls(E.cor(c))!=E.G.zero_class())
            corrupt=E.cor(c,missing=True)
            check(E.resP(corrupt)==E.norm(c),
                  "negative fixture rejected: missing coset summand changes restriction norm")
            print("FAIL: negative fixture unexpectedly passed")
            return 2
        total=0
        for name,E in examples():
            pz,pb,pc,inv,gz,gb,gc,qz,tested,nt,nr,cd=E.verify()
            total+=tested
            print(f"{name}: P Z/B/H1={pz}/{pb}/{pc}; invariant H1={inv}; G Z/B/H1={gz}/{gb}/{gc}; Q cocycles={qz}")
            print(f"  nonzero transfers {nt}; noninvariant reps of invariant classes {nr}; cor-res cochain differences {cd}")
        print(f"Generator assignments enumerated: {total}")
        print("PASS: actual finite H1 examples only (not arbitrary degree or homotopy assembly proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__=="__main__":
    raise SystemExit(main())
