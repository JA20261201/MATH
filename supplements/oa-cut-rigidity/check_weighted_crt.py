#!/usr/bin/env python3
"""Cycle21: local six-versus-seven witnesses and simultaneous integral CRT lifts.
Python >=3.9, standard library; no network. All results concern the weighted ternary pencil."""
from itertools import product, permutations, combinations
from math import prod, gcd
from fractions import Fraction
from random import Random

N=range(3)
T=list(product(N,repeat=3))
I=(1,0,0); x=(0,1,0); y=(0,0,1)
ts=[I,x,y]; es=[(1,-1,-1),x,y]
E=[(i,(i+1)%3,(i-1)%3) for i in N]
O=[(i,(i-1)%3,(i+1)%3) for i in N]
D=[(i,i,i) for i in N]
def scale(a,X): return tuple(a*z for z in X)
def mul(X,Y,L):
    a,b,c=X; d,e,f=Y; s=1-L
    return (a*d-L*s*(b*e+c*f)+L*L*(b*f+c*e),
            a*e+b*d+s*b*e+L*c*f,a*f+c*d+L*b*e+s*c*f)
def dot(X,Y): return sum(a*b for a,b in zip(X,Y))
def crt(vals,mods):
    out,M=0,1
    for val,m in zip(vals,mods):
        assert gcd(M,m)==1
        out += M*((val-out)*pow(M,-1,m)%m)
        M*=m
    return out%M
def tensor(d,b,c):
    out={}
    for i,j,k in T:
        t=(i,j,k); v=d[i] if t in D else 0
        w=b[i] if t in E else c[i] if t in O else 0
        out[t]=(v,w)
    return out

def local_template(q,d,b,c):
    B,C=prod(b),prod(c)
    if (B-C)%q==0:
        assert gcd(B*C,q)==1
        r=[(b[i]*pow(c[i],-1,q))%q for i in N]
        v=[1,r[0]*r[1]%q,r[1]]
        u=[b[i]*pow(v[(i+1)%3],-1,q)%q for i in N]
        return (1,[scale(u[i],ts[i]) for i in N],
                [scale(v[j],ts[j]) for j in N],ts,(1,0,0),
                [u[i]*v[i] for i in N])
    zc=all(a%q==0 for a in c); zb=all(a%q==0 for a in b)
    if not zc and not zb: return None
    assert zc!=zb
    s=1 if zc else -1; w=b if zc else c
    return (0,[scale(w[i],es[i]) for i in N],
            [es[(j-s)%3] for j in N],[es[(k+s)%3] for k in N],
            (3,1,1),[0]*3)

def build(pps,d,b,c):
    """pps is supplied as the distinct prime powers (p,p**v); all outputs integers."""
    qs=[q for p,q in pps];Q=prod(qs)
    assert gcd(Q,prod(d))==1 and gcd(gcd(prod(b),prod(c)),Q)==1
    locals_=[local_template(q,d,b,c) for q in qs]
    if any(v is None for v in locals_):return None
    def glue(objs):
        if isinstance(objs[0],int):return crt(objs,qs)
        return [glue([v[i] for v in objs]) for i in range(len(objs[0]))]
    l,F,G,H,ell,a=glue(locals_)
    # v=x-y, v(v^2-(1-4*l))=0 with three distinct roots over C:
    assert 1-4*l!=0
    W={}
    for i,j,k in T:
        z=dot(ell,mul(mul(F[i],G[j],l),H[k],l))
        W[i,j,k]=(d[i] if i==j==k else 0,z-(a[i] if i==j==k else 0))
    ref=tensor(d,b,c)
    assert all(all((v-u)%Q==0 for v,u in zip(W[t],ref[t])) for t in T)
    return l,W,(F,G,H,ell,a)

def edges():
    by={}
    for i,e in enumerate(E):
        for j,o in enumerate(O):
            k=next(k for k in N if e[k]==o[k])
            for u in N:
                ei=list(e);oi=list(o);ei[k]=oi[k]=u; ei=tuple(ei);oi=tuple(oi)
                by.setdefault(tuple(sorted(ei)),[]).append((ei,oi,i,j))
    return by

def symbolic_triangles():
    """Record all six literal signed determinants as monomials with formal coefficients."""
    by=edges(); other=by.pop((0,1,2))
    assert len(other)==9 and set((i,j) for _,_,i,j in other)==set(product(N,repeat=2))
    sigs=[]
    for key,rows in sorted(by.items()):
        vs=sorted({u for e,o,i,j in rows for u in (e,o)})
        assert len(vs)==3 and len(rows)==3
        mon={}
        for perm in permutations(N):
            s=(-1)**sum(perm[i]>perm[j] for i,j in combinations(N,2)); m=[]
            for a,col in enumerate(perm):
                e,o,i,j=rows[a]
                if vs[col]==o:m.append(i)
                elif vs[col]==e:s=-s;m.append(3+j)
                else:s=0;break
            if s:mon[tuple(sorted(m))]=mon.get(tuple(sorted(m)),0)+s
        assert len(mon)==2 and mon[(0,1,2)] in (-1,1) and mon[(3,4,5)]==-mon[(0,1,2)]
        sigs.append((key,mon[(0,1,2)]))
    return sigs

def graph_matrix(b,c):
    M=[]
    for rows in edges().values():
        for e,o,i,j in rows:
            z=[0]*27;z[T.index(o)]=b[i];z[T.index(e)]=-c[j];M.append(z)
    return M

def kernel_reduction_dimension(M,p,q):
    """Dimension over F_p of reductions of solutions over Z/(p^v), using unit operations."""
    A=[[v%q for v in row] for row in M];m,n=len(A),len(A[0]);k=0
    while k<min(m,n):
        piv=min(((gcd(A[i][j],q),i,j) for i in range(k,m) for j in range(k,n) if A[i][j]),
                default=None)
        if piv is None:break
        h,i,j=piv; A[k],A[i]=A[i],A[k]
        for row in A:row[k],row[j]=row[j],row[k]
        iv=pow(A[k][k]//h,-1,q)
        A[k]=[v*iv%q for v in A[k]]
        assert A[k][k]==h
        for i in range(k+1,m):
            v=A[i][k]
            if not v:continue
            assert v%h==0
            A[i]=[(a-(v//h)*b)%q for a,b in zip(A[i],A[k])]
        # Clear the remaining pivot row by column operations. The pivot column
        # is zero off the diagonal, so this does not alter the trailing matrix.
        for j in range(k+1,n):
            assert A[k][j]%h==0
            A[k][j]=0
        k+=1
    return n-k

def rank(M):
    A=[[Fraction(z) for z in row] for row in M];r=0
    for j in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[r]=A[r],A[i]
        for i in range(r+1,len(A)):
            if A[i][j]:
                w=A[i][j]/A[r][j];A[i]=[a-w*b for a,b in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r

def balanced_ranks(W):
    vals=[]
    for p in combinations(range(3),2):
        k=next(k for k in N if k not in p)
        M=[]
        for i,j in product(N,repeat=2):
            z=[]
            for n,v in product(N,range(2)):
                ix=[0]*3;ix[p[0]]=i;ix[p[1]]=j;ix[k]=n;z.append(W[tuple(ix)][v])
            M.append(z)
        vals.append(rank(M))
    return tuple(vals)

def main():
    sigs=symbolic_triangles()
    print("Triangle monodromy: lexicographic multisets and signs of B-C",sigs)
    for L in [-4,-1,0,1,2,3,7]:
        for a,b,c in product(ts,repeat=3):
            assert mul(mul(a,b,L),c,L)==mul(a,mul(b,c,L),L)
        V=(0,1,-1); assert mul(mul(V,V,L),V,L)==scale(1-4*L,V)
    rng=Random(216)
    count={4:0,6:0,10:0}
    for p,q in [(2,2),(2,4),(2,8),(3,3),(3,9),(5,5)]:
        b=(1,1,(p+1));d=(1,1,1);units=[i for i in range(1,q) if i%p]
        candidates=list(product(range(q),repeat=3)) if q<=5 else [tuple(rng.randrange(q) for _ in N) for _ in range(65)]
        candidates.extend([(0,0,0),(0,0,q//p),(b[0]%q,b[1]%q,b[2]%q)])
        for c in candidates:
            h=kernel_reduction_dimension(graph_matrix(b,c),p,q)
            expect=10 if (prod(b)-prod(c))%q==0 else 6 if all(v%q==0 for v in c) else 4
            assert h==expect and (build([(p,q)],d,b,c) is not None)==(h!=4)
            count[h]+=1
    print("Exact local-ring kernel reduction dimensions and counts:",count)
    checked=0
    for pps in [[(2,2),(3,3)],[(2,4),(3,9)],[(2,8),(3,9),(5,5)]]:
        qs=[q for _,q in pps];Q=prod(qs)
        for modes in product(range(3),repeat=len(qs)): # balanced, E-only, O-only
            for _ in range(3):
                bs=[];cs=[]
                for m,(p,q) in zip(modes,pps):
                    us=[u for u in range(q) if u%p]
                    b=[rng.choice(us) for _ in N];c=[rng.choice(us) for _ in N]
                    if m==0:c[2]=prod(b)*pow(c[0]*c[1],-1,q)%q
                    if m==1:c=[0]*3
                    if m==2:b=[0]*3
                    bs.append(b);cs.append(c)
                d=(1,1+Q,1-Q);b=[crt([a[i] for a in bs],qs) for i in N];c=[crt([a[i] for a in cs],qs) for i in N]
                L,W,tmp=build(pps,d,b,c);assert balanced_ranks(W)==(6,6,6);checked+=1
    print("Mixed integral lifts, each with all three balanced ranks exactly six:",checked)
    Q=6;L=3;d=b=[1]*3;c=[3]*3
    def aff(a,b):return tuple(3*x-2*y for x,y in zip(a,b))
    F=[aff(ts[i],es[i]) for i in N]
    G=[aff(ts[j],es[(j-1)%3]) for j in N]
    H=[aff(ts[k],es[(k+1)%3]) for k in N]
    W={t:(int(t[0]==t[1]==t[2]),dot((3,4,4),mul(mul(F[t[0]],G[t[1]],L),H[t[2]],L))-3*int(t[0]==t[1]==t[2])) for t in T}
    tar=tensor(d,b,c)
    assert all(all((a-b)%6==0 for a,b in zip(W[t],tar[t])) for t in T)
    assert balanced_ranks(W)==(6,6,6)
    print("Q=6 literal example, psi coefficients in lexical order:",[W[t][1] for t in T])
    # Independent audit example: E-only mod 4, O-only mod 5, balanced mod 3.
    Q=60;L=-20;d=(1,7,11);b=(5,5,5);c=(4,4,8)
    F=((29,-9,-9),(0,-11,0),(0,0,-7))
    G=((-20,-24,-15),(-15,-5,-9),(-24,9,-16))
    H=((-20,-15,-24),(-24,4,9),(-15,-9,-5))
    raw={t:dot((43,21,21),mul(mul(F[t[0]],G[t[1]],L),H[t[2]],L)) for t in T}
    assert [raw[i,i,i] for i in N]==[-181016800,-2578400,-81359600]
    W={t:(d[t[0]]*int(t[0]==t[1]==t[2]),raw[t]-(raw[t] if t[0]==t[1]==t[2] else 0)) for t in T}
    tar=tensor(d,b,c)
    assert all(all((a-b)%Q==0 for a,b in zip(W[t],tar[t])) for t in T)
    assert balanced_ranks(W)==(6,6,6)
    assert kernel_reduction_dimension(graph_matrix(b,c),3,9)==4
    print("Q=60 three-type lift checked; modulo 180 has a bad factor 9.")
    print("Exact written rank-3 interpolation gives rank-6 upper bounds; tests alone do not certify border rank.")
if __name__=='__main__': main()

