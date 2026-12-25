"""Exact lattice and finite Smith tests. Python 3 + SymPy 1.14. No search over Yeo counterexamples."""
from collections import Counter
from random import Random
from sympy import Matrix,eye,zeros,diag,ZZ
from sympy.matrices.normalforms import hermite_normal_form as hnf,smith_normal_form as snf,smith_normal_decomp
rng=Random(775331)
ct=Counter()
def vals(M):
    W=snf(M,domain=ZZ)
    return sorted((abs(int(W[j,j])) & -abs(int(W[j,j]))).bit_length()-1
                  for j in range(min(W.shape)) if W[j,j])
def params(W):
    w=vals(W)
    return sum(w),sum(v>0 for v in w)
def ent(M):
    assert all(x.is_Integer for x in M)
    return M.applyfunc(int)
def fin(nu):
    return [sum(x>=j for x in nu) for j in range(1,44)]
def Qparams(X,Y,A):
    return params(ent(Y.inv()*X).row_join(ent(Y.inv()*A*Y)))
def one(T,A):
    r,n=T.shape
    K=T*T.T; V=hnf(T); L=ent(K*V.inv().T)
    assert A*K==K*A.T
    ent(V.inv()*L);ent(L.inv()*K)
    ent(V.inv()*A*V);ent(L.inv()*A*L)
    ell,_=params(K); i,_=params(V)
    # Independent pure-lattice computation in the ambient integral basis.
    S,U,Y=smith_normal_decomp(T,domain=ZZ)
    assert S==U*T*Y and abs(Y.det())==1
    pure=Y[:,r:]
    c1,c2=params(pure.T*pure)
    assert sorted(v for v in vals(pure.T*pure) if v)==sorted(v for v in vals(ent(V.inv()*L)) if v)
    assert c1==ell-2*i
    ka,ta=Qparams(K,V,A); kb,tb=Qparams(K,L,A)
    ct['Gram instances']+=1
    ct['proper coisotropic']+=int(i>0)
    ct['nontrivial residual discriminant']+=int(c2>0)
    ct['snake budget strictly below index']+=int(ka<ell-i or kb<i)
    for h in (3,7,34,35):
        # Include a free spectator/large finite extension; only tests the
        # local algebraic inequalities, not existence of a minimum exterior.
        C=diag(4*eye(r)+A,2**h)
        for j in range(r): C[j,r]=rng.choice([0,1,2,8,2**h])
        def core(N):
            upper=N.col_join(zeros(1,r))
            lower=ent(N.inv()*K).row_join(zeros(r,1))
            return C.row_join(upper).col_join(lower.row_join(ent(-N.inv()*A*N)))
        a,u,b=map(lambda Z:fin(vals(core(Z))),(K,V,eye(r)))
        assert sum(max(0,x-y) for x,y in zip(u,a))<=ka
        assert sum(max(0,x-y) for x,y in zip(u,b))<=kb
        assert max(x-y for x,y in zip(u,a))<=ta
        assert max(x-y for x,y in zip(u,b))<=tb
        ct['Smith triples']+=1
        ct['unequal profiles']+=int(a!=u or b!=u)
        ct['nonzero actual core at high layers']+=int(sum(u[33:])>0)
        for j in (32,33,34):
            old=(a[j]+b[j]+ell)//2
            refined=min(a[j]+min(ka,ta),b[j]+min(kb,tb))
            assert u[j]<=refined
            ct['sharper individual actual-subgroup high bound']+=int(refined<old)
T0=Matrix([[1,1],[1,-1]])
for T in (T0, eye(2).row_join(eye(2))):
    one(T,Matrix([[-3,-1],[-1,-1]]))
    one(T,Matrix([[-1,-1],[-1,-3]]))
for r in (1,2,3):
    for it in range(30):
        T=Matrix(r,r+2,lambda i,j:rng.randint(-2,2))
        if T.rank()!=r:continue
        A=rng.choice((-4,-2,0,2,4))*eye(r)
        one(T,A)
# Same G and F, two boundary images: algebraic comparisons only.
for T in [Matrix([[1,1,1,1]]),Matrix([[2,0,0,0]])]:one(T,Matrix([[-2]]))
# Full localized matrices with identical F,G and genuinely different N:
# the d=4 symmetric involution H/sqrt(4), one coordinate in D, plus a
# spectator with an asymmetric incoming coupling. Its nonzero diagonal
# leaves the rational kernel unchanged with zero spectator coordinate.
W4=Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
for H in (Matrix([[0,2],[2,0]]),zeros(4).row_join(W4).col_join(W4.T.row_join(zeros(4)))):
    assert H*H==4*eye(H.rows)
    for h in (3,5,33,34,35,37):
        for z in (0,1,2,4,8):
            C0=H+2*eye(H.rows)
            C=diag(C0,2**h)
            C[0,-1]=z
            order=[0,H.rows]+list(range(1,H.rows))
            C=C.extract(order,order)
            Def=C-4*eye(C.rows)
            kvec=Matrix.hstack(*C.nullspace())
            Z=Def+4*kvec*(kvec.T*kvec).inv()*kvec.T
            assert Z[2:,:]==zeros(C.rows-2,C.rows) and Z[:,2:]==zeros(C.rows,C.rows-2)
            T=Def[:1,2:]
            assert T*T.T==Matrix([[4]])
            V=hnf(T)
            n=int(V[0,0])
            W=lambda t: Matrix([[2,z,t],[0,2**h,0],[4//t,0,2]])
            a,u,b=map(lambda t:fin(vals(W(t))),(4,n,1))
            f=fin(vals(C))
            e=params(ent(V.inv()*(4*V.inv().T)))[1]
            # Directly exercise the high-layer discrepancy and upper charge
            # formula on these concrete full matrices (no minimality inferred).
            assert sum(max(0,x-y) for x,y in zip(f[2:],u[2:]))<=e
            assert all(x<=y for x,y in zip(f[2:],u[1:]))
            ct['full localized exact charge controls']+=1
            ct['ambient charge positive at high layers']+=int(any(x>y for x,y in zip(f[2:],u[2:])))
# Independently enumerate all nontrivial vertex cuts of the bipartite
# 8-vertex signed Hadamard host; compute actual even-Gram component count.
host=zeros(4).row_join(W4).col_join(W4.T.row_join(zeros(4)))
def checkcut(host,mask,name='Hadamard8'):
    I=[j for j in range(host.rows) if (mask>>j)&1]
    O=[j for j in range(host.rows) if j not in I]
    F=host.extract(I,I)-2*eye(len(I)); B=host.extract(I,O)
    D,U,Y=smith_normal_decomp(B,domain=ZZ)
    r=B.rank()
    if not r:return
    P=U.inv()[:,:r];T=(U*B)[:r,:];K=T*T.T;Aa=(U*F*P)[:r,:]
    assert F*P==P*Aa and Aa*Aa+4*Aa==-K*(P.T*P)
    V=hnf(T);L=ent(K*V.inv().T)
    e0=params(ent(V.inv()*L))[1]
    e=Qparams(L,V,Aa)[1]
    seen=set(); ec=0
    while set(O)-seen:
        stack=[next(iter(set(O)-seen))]; group=[]
        while stack:
            u=stack.pop()
            if u in seen:continue
            seen.add(u);group.append(u)
            stack += [v for v in O if v not in seen and u!=v and host[u,v]!=0]
        cut=host.extract(I,group)
        _,_,V0=smith_normal_decomp(cut,domain=ZZ)
        free=V0[:,cut.rank():]
        ec+=int(params(free.T*free)[1]>0)
    assert ec<=e<=e0
    ct['actual host cuts component coinvariant check']+=1
    ct['nonzero true even-Gram component count']+=int(ec>0)
    if e<e0 and ct['F-aware charge bound strictly stronger']==0:print('strict host example (host, defect mask, rank, coinvariants, independently counted even components):',name,hex(mask),e0,e,ec)
    ct['F-aware charge bound strictly stronger']+=int(e<e0)
for mask in range(1,255):checkcut(host,mask)
from runpy import run_path
from pathlib import Path
makehost=run_path(str(Path(__file__).with_name("primitive-islands.py")))["host"]
for tag,n in [('T',5),('T',8),('S',14),('S',16)]:
    H=Matrix(makehost(tag,n))
    for mask in sorted({rng.randrange(1,2**H.rows-1) for _ in range(48)}):
        checkcut(H,mask,tag+str(H.rows))
# Exact full-matrix one-bit loss family: fixed direct witnesses.
H=Matrix(makehost('T',4));C=2*eye(8)+H
B=H[:4,4:];G=B*B.T;F=H[:4,:4]-2*eye(4)
N=Matrix([[-1,0],[1,0],[0,1],[0,1]])
assert N==hnf(B)
ix=[0,2];U=N[ix,:].inv()
J=(F+4*eye(4)).row_join(N).col_join((U*G[ix,:]).row_join(-U*(F*N)[ix,:]))
z=Matrix([-1,-1,-1,1,0,0,0,0]);zc=z[:4,:].col_join(zeros(2,1));I=eye(8)
assert C*(-I[:,0]-I[:,1])==2*z
w=I[:,1]-I[:,4]
assert all(not x%2 for x in w.T*C) and (w.T*z)[0]%2
assert J*Matrix([-1,0,0,0,-1,0])==zc
for h in (2,3,7,32,34,35,48):
    To=lambda C,z:C.row_join(z).col_join(zeros(1,C.cols).row_join(Matrix([[2**h]])))
    assert max(vals(To(C,z)))==h+1 and max(vals(To(J,zc)))==h
    ct['positive full-matrix one-bit sharpness controls']+=1
for n in (1,3,7,16,17,19):
    chain=4*eye(n)
    for k in range(n-1):chain[k,k+1]=1
    def attach(base,v):
        top=v.row_join(zeros(v.rows,n-1))
        return base.row_join(top).col_join(zeros(n,base.cols).row_join(chain))
    Ffull=attach(C,z);core=attach(J,zc)
    assert max(vals(Ffull))==2*n+1 and max(vals(core))==2*n
    resid=Ffull-diag(C,4*eye(n))
    assert (resid.T*resid).trace()==n+3
    if n==17:
        assert sum(v>=35 for v in vals(Ffull))==1 and sum(v>=35 for v in vals(core))==0
        assert sum(v>=34 for v in vals(core))==1
    ct['linear-excess full-matrix sharpness controls']+=1
assert all(ct[k]>0 for k in ('proper coisotropic','nontrivial residual discriminant',
    'snake budget strictly below index','unequal profiles','nonzero actual core at high layers',
    'sharper individual actual-subgroup high bound'))
for k,v in sorted(ct.items()):print(k, v)
