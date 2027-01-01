#!/usr/bin/env python3
"""Finite exact replay: common-jet structural recognition for split rings.
Only standard library, no inputs or network.
Run python3 -I -B verify.py [--negative-fixture].
"""
from itertools import combinations, product
from collections import Counter
import sys


class Failure(Exception):
    pass


def require(ok, why):
    if not ok:
        raise Failure(why)


def rref(rows, n, p):
    a=[[x%p for x in row] for row in rows]
    k=0
    piv=[]
    for j in range(n):
        q=next((i for i in range(k,len(a)) if a[i][j]),None)
        if q is None:
            continue
        a[k],a[q]=a[q],a[k]
        c=pow(a[k][j],-1,p)
        a[k]=[(x*c)%p for x in a[k]]
        for i,row in enumerate(a):
            if i!=k and row[j]:
                a[i]=[(x-row[j]*y)%p for x,y in zip(row,a[k])]
        piv.append(j)
        k+=1
        if k==len(a):
            break
    return tuple(tuple(row) for row in a[:k]),piv


def basis(rows,n,p):
    return rref(rows,n,p)[0]


def nullspace(rows,n,p):
    a,piv=rref(rows,n,p)
    out=[]
    for j in range(n):
        if j not in piv:
            row=[0]*n
            row[j]=1
            for i,k in enumerate(piv):
                row[k]=-a[i][j]%p
            out.append(tuple(row))
    return tuple(out)


def unit(n,j):
    return tuple(int(i==j) for i in range(n))


def dot(a,b,p):
    return sum(x*y for x,y in zip(a,b))%p


def member(v,ann,p):
    return all(dot(v,a,p)==0 for a in ann)


def all_subspaces(n,p):
    # Each row-reduced echelon matrix represents one linear subspace.
    for k in range(n+1):
        for piv in combinations(range(n),k):
            free=[(i,j) for i,a in enumerate(piv)
                  for j in range(a+1,n) if j not in piv]
            for vals in product(range(p),repeat=len(free)):
                rows=[list(unit(n,j)) for j in piv]
                for (i,j),v in zip(free,vals):
                    rows[i][j]=v
                yield tuple(tuple(v) for v in rows)


class Ring:
    def __init__(self,r,N,p):
        self.r,self.N,self.p=r,N,p
        self.n=r*N
        self.units=[unit(self.n,i) for i in range(self.n)]
        self.one=tuple(int(i%N==0) for i in range(self.n))
        self.t=tuple(int(i%N==1) for i in range(self.n))
        self.diag=[tuple(int(i%N==a) for i in range(self.n)) for a in range(N)]

    def mul(self,v,w):
        r,N,p=self.r,self.N,self.p
        return tuple(sum(v[i*N+a]*w[i*N+j-a] for a in range(j+1))%p
                     for i in range(r) for j in range(N))

    def shift(self,v,s=1):
        N=self.N
        return tuple(v[i-s] if i%N>=s else 0 for i in range(self.n))

    def colon(self,M,K):
        # {b in B : b M is contained in K}; dual linear constraints.
        ann=nullspace(K,self.n,self.p)
        rows=[]
        for m in M:
            products=[self.mul(e,m) for e in self.units]
            rows.extend(tuple(dot(a,c,self.p) for c in products) for a in ann)
        return basis(nullspace(rows,self.n,self.p),self.n,self.p)

    def lift(self,M):
        # Preimage under truncation to one less jet.
        N=self.N
        out=[tuple(0 if j==N-1 else row[i*(N-1)+j]
                   for i in range(self.r) for j in range(N)) for row in M]
        out += [self.units[i*N+N-1] for i in range(self.r)]
        return basis(out,self.n,self.p)

    def project(self,M,indices):
        return basis([tuple(row[i] for i in indices) for row in M],
                     len(indices),self.p)


def structural(ring,R,check_dual=True):
    r,N,p,n=ring.r,ring.N,ring.p,ring.n
    ann=nullspace(R,n,p)
    c=[next((a for a in range(N) if member(ring.units[i*N+a],ann,p)),N)
       for i in range(r)]
    s=max(c)
    require(s>=1,'regular or split ring unexpectedly passed')
    I=[i for i in range(r) if c[i]==s]
    # Common-jet equality independently compares the actual entire rowspace.
    J=basis(ring.diag+[ring.units[i*N+a] for i in range(r) for a in range(s,N)],n,p)
    common=R==J
    # E is the inverse image of R under multiplication by t^(s-1).
    pre_constraints=[tuple(dot(a,ring.shift(u,s-1),p) for u in ring.units) for a in ann]
    E=basis(nullspace(pre_constraints,n,p),n,p)
    # P imposes zero residue in precisely the branches of maximal conductor.
    P=basis(nullspace(pre_constraints+[ring.units[i*N] for i in I],n,p),n,p)
    res=ring.project(E,[i*N for i in I])
    d=len(res)
    require(d==len(E)-len(P),'residue quotient dimension mismatch')
    # Compute branch ideals by all projected valuations, without relying
    # on the asserted indicator formula.
    vals=lambda M,i: next((a for a in range(N)
                            if any(v[i*N+a] for v in M)),N)
    lam=tuple(vals(P,i)-vals(E,i) for i in range(r))
    require(lam==tuple(int(i in I) for i in range(r)),'normalized length mismatch')
    sigma=sum(lam)
    require((d-sigma)%(r-1)==0 if common else (d-sigma)%(r-1)!=0,
            'common-jet congruence separation failed')
    if check_dual:
        # Extra jet makes tR exact. For M=E,P we have tB ⊆ M ⊆ B,
        # so tM*⊆B. Compute tM*=(tR:M) and M**=(tR:tM*).
        # M**⊆B follows since M* contains conductor and (R:conductor)=B.
        # Thus the truncated colon tests are exact for these lattices.
        ext=Ring(r,N+1,p)
        RR=ext.lift(R)
        tR=basis([ext.shift(v) for v in RR],ext.n,p)
        for M in (E,P):
            MM=ext.lift(M)
            scaled_dual=ext.colon(MM,tR)
            double=ext.colon(scaled_dual,tR)
            require(double==MM,'truncated double-dual mismatch')
    return common,tuple(c),len(I),d,lam


def enumerate_rings(r,N,p):
    ring=Ring(r,N,p)
    # A finite local subalgebra containing the common t has diagonal
    # residue; conversely diagonal residue ensures locality. Every such
    # subspace containing the diagonal polynomial ring is represented in
    # its complement by the positive-degree coordinates of branches 1..r-1.
    dims=(r-1)*(N-1)
    coords=[i*N+a for i in range(1,r) for a in range(1,N)]
    tested=closed=0
    outcomes=Counter()
    examples={}
    for S in all_subspaces(dims,p):
        lifted=[]
        for row in S:
            v=[0]*ring.n
            for i,a in zip(coords,row):
                v[i]=a
            lifted.append(tuple(v))
        R=basis(ring.diag+lifted,ring.n,p)
        ann=nullspace(R,ring.n,p)
        tested+=1
        if not all(member(ring.shift(v),ann,p) for v in R):
            continue
        if not all(member(ring.mul(v,w),ann,p) for i,v in enumerate(R) for w in R[i:]):
            continue
        closed+=1
        common,c,i,d,lam=structural(ring,R)
        outcomes[('common' if common else 'noncommon',i,d)] += 1
        examples.setdefault((common,i,d),(c,lam))
    require(sum(outcomes.values())==closed,'count mismatch')
    print(f'F{p}, branches={r}, jets={N}: {tested} subspaces; {closed} local subalgebras')
    for key,v in sorted(outcomes.items()):
        s,i,d=key
        c,lam=examples[s=='common',i,d]
        print(f'  {s}, |I|={i}, d={d}: {v}; example c={c}, lambda={lam}')


def negative_fixture():
    # Noncommon ring with c=(1,2,2). The structural test must detect
    # failure if we falsify the measured quotient length as a congruent one.
    ring=Ring(3,3,2)
    R=basis(ring.diag+[ring.units[1]]+
            [ring.units[i*3+2] for i in range(3)],ring.n,ring.p)
    common,c,i,d,lam=structural(ring,R)
    require(not common,'negative example must be noncommon')
    require((d-sum(lam))%(ring.r-1)!=0,'negative example not detected')
    forged=next(x for x in range(d,d+ring.r) if (x-sum(lam))%(ring.r-1)==0)
    require(forged==d,'tampered quotient length differs from rank measurement')


class ResidueJet:
    """One branch with residue F_(2^f), as a vector space over F2."""
    def __init__(self,f,N,poly):
        self.f,self.N,self.poly=f,N,poly
        self.n=f*N
        self.units=[unit(self.n,i) for i in range(self.n)]

    def field_mul(self,a,b):
        result=0
        while b:
            if b&1: result^=a
            b>>=1
            a<<=1
            if a&(1<<self.f): a^=self.poly
        return result

    def field_pow(self,a,n):
        v=1
        for _ in range(n): v=self.field_mul(v,a)
        return v

    def coefficient(self,v,j):
        return sum(v[j*self.f+a]<<a for a in range(self.f))

    def mul(self,v,w):
        out=[]
        for j in range(self.N):
            c=0
            for a in range(j+1):
                c^=self.field_mul(self.coefficient(v,a),self.coefficient(w,j-a))
            out.extend((c>>a)&1 for a in range(self.f))
        return tuple(out)

    def shift(self,v):
        return (0,)*self.f+tuple(v[:-self.f])

    def colon(self,M,K):
        ann=nullspace(K,self.n,2)
        rows=[]
        for m in M:
            products=[self.mul(e,m) for e in self.units]
            rows.extend(tuple(dot(a,c,2) for c in products) for a in ann)
        return basis(nullspace(rows,self.n,2),self.n,2)

    def lift(self,M):
        return basis([tuple(v)+(0,)*self.f for v in M]+self.units[-self.f:],
                     self.n,2)


def residue_examples():
    # The two-jet rings model the degree-three sanity check and
    # degree-four parity example over finite separable residue fields.
    for f,poly in ((3,0b1011),(4,0b10011)):
        jet=ResidueJet(f,2,poly)
        require(all(jet.field_pow(a,(1<<f)-1)==1 for a in range(1,1<<f)),
                'residue field irreducibility')
        if f==3:
            w=2
        else:
            w=next(a for a in range(2,1<<f) if jet.field_pow(a,4)==a)
            require({a for a in range(1<<f) if jet.field_pow(a,4)==a}==
                    {0,1,w,1^w}, 'quadratic intermediate field mismatch')
        t_w=tuple([0]*f+[(w>>a)&1 for a in range(f)])
        R=basis([jet.units[0],jet.units[f],t_w],jet.n,2)
        if f==3:
            # R=k+tW+t²B ⊂ k+tB : same normalized lattice, d=1.
            P=R
            Q=basis([jet.units[0]]+jet.units[f:],jet.n,2)
        else:
            # tB ⊂ L+tB : d=2, normalized length one.
            P=basis(jet.units[f:],jet.n,2)
            w_res=tuple([(w>>a)&1 for a in range(f)]+[0]*f)
            Q=basis([jet.units[0],w_res]+jet.units[f:],jet.n,2)
        require(all(member(v,nullspace(Q,jet.n,2),2) for v in P),
                'example inclusion failed')
        require(all(member(jet.mul(x,y),nullspace(R,jet.n,2),2)
                    for x in R for y in R),'residue example not a ring')
        for M in (P,Q):
            require(all(member(jet.mul(x,y),nullspace(M,jet.n,2),2)
                        for x in R for y in M),'residue example not an R-module')
            ext=ResidueJet(f,3,poly)
            RR=ext.lift(R); MM=ext.lift(M)
            tR=basis([ext.shift(v) for v in RR],ext.n,2)
            require(ext.colon(ext.colon(MM,tR),tR)==MM,
                    'residue example double-dual failure')
        d=len(Q)-len(P)
        val=lambda M: next((j for j in range(2)
                            if any(jet.coefficient(v,j) for v in M)),2)
        lam=val(P)-val(Q)
        # Both quotients are killed by the maximal ideal.
        maxideal=[v for v in R if jet.coefficient(v,0)==0]
        require(all(member(jet.mul(x,y),nullspace(P,jet.n,2),2)
                    for x in maxideal for y in Q),'quotient not killed by maximal ideal')
        require((d,lam)==((1,0) if f==3 else (2,1)),'wrong residue witness')
        require((d-f*lam)%(f-1)!=0,'residue witness does not violate congruence')
        print(f'one branch, residue degree {f}: exact finite-field reflexive witness d={d}, lambda={lam}')

    # Section 5: check every ordered pair of summand multiplicity triples
    # of equal rank n. Use actual dimensions, not the parity proof.
    comparisons=0
    for n in range(1,13):
        dims=[]
        for c in range(n+1):
            for a in range(n-c+1):
                b=n-c-a
                dims.append((c+2*a+4*b,2*c+4*a+4*b))
        for u,v in product(dims,repeat=2):
            require(not (all(x<=y for x,y in zip(u,v)) and
                         sum(v)-sum(u)==1),'degree-four parity counterexample')
            comparisons+=1
    require((1-4*1)%3==0,'degree-four d=1 lambda=1 congruence')
    print(f'degree-four parity: {comparisons} ordered equal-rank triple pairs, ranks 1..12; no d=1 fixed-lattice increment')


def main():
    if sys.argv[1:]==['--negative-fixture']:
        negative_fixture()
        raise Failure('negative fixture unexpectedly passed')
    require(not sys.argv[1:],'usage: verify.py [--negative-fixture]')
    print('Common-jet structural recognition: finite exact replay')
    enumerate_rings(3,3,2)
    enumerate_rings(3,4,2)
    enumerate_rings(3,3,3)
    enumerate_rings(4,3,2)
    residue_examples()
    try:
        negative_fixture()
    except Failure as e:
        require(str(e)=='tampered quotient length differs from rank measurement',
                'wrong negative failure: '+str(e))
    else:
        raise Failure('negative fixture unexpectedly passed')
    print('PASS: exact finite subalgebra, conductor, quotient, branch-length, double-dual and residue-degree checks; not a proof checker')


if __name__=='__main__':
    try:
        main()
    except Failure as e:
        print('FAIL: '+str(e),file=sys.stderr)
        sys.exit(1)
