"""Exact integer/prime cyclotomic Fourier checks; no floating roots or CP oracle."""
from fractions import Fraction
from itertools import product
from collections import Counter
from random import Random

def words(p,m):return list(product(range(p),repeat=m))
def dot(x,y,p):return sum(a*b for a,b in zip(x,y))%p
def add(x,y,p):return tuple((a+b)%p for a,b in zip(x,y))
def sub(x,y,p):return tuple((a-b)%p for a,b in zip(x,y))
def scale(a,x,p):return tuple(a*b%p for b in x)
def bins(f,y,p):
    out=[0]*p
    for x,v in f.items():
        if v:out[dot(x,y,p)]+=v
    return out
def zero_bin(b):return all(x==b[0] for x in b)
def int_bin(b):
    assert all(x==b[1] for x in b[1:])
    return b[0]-b[1]
def fourier_support(f,G,p):
    return {y for y in G if not zero_bin(bins(f,y,p))}
def rank(A,p=None):
    A=[list(map(Fraction,row)) if p is None else [x%p for x in row] for row in A]
    n,m=len(A),len(A[0]);i=0
    for j in range(m):
        z=next((z for z in range(i,n) if A[z][j]),None)
        if z is None:continue
        A[i],A[z]=A[z],A[i]
        a=A[i][j]
        for z in range(i+1,n):
            if not A[z][j]:continue
            q=A[z][j]/a if p is None else A[z][j]*pow(a,-1,p)%p
            for k in range(j,m):
                A[z][k]-=q*A[i][k]
                if p:A[z][k]%=p
        i+=1
        if i==n:break
    return i

def norm_square(b):
    # |sum b_i ζ^i|² averaged over the nonzero prime-field automorphisms.
    p=len(b)
    return Fraction(p*sum(x*x for x in b)-sum(b)**2,p-1)

def centered(r,W):
    W=abs(W);r%=W
    return r if r<=W//2 else r-W

def oa(p):
    C={(a,b,(a+b)%p,(a+2*b)%p) for a,b in product(range(p),repeat=2)}
    G=words(p,4);D={y for y in G if all(dot(x,y,p)==0 for x in C)}
    n=p*p;assert len(C)==len(D)==n
    from itertools import combinations
    for I in combinations(range(4),2):
        assert len({tuple(x[i] for i in I) for x in C})==n
        assert len({tuple(x[i] for i in I) for x in D})==n
    return C,G,D

def exact_orbit_check(C,G,D,p,d,Q,R,B):
    n=len(C)
    f={x:d*int(x in C)+d*Q*B.get(x,0)+R.get(x,0) for x in G}
    assert all(f[add(x,c,p)]==f[x] for x in G for c in C)
    Rp={x:centered(R.get(x,0),d*Q) for x in G}
    Bp={x:(f[x]-d*int(x in C)-Rp[x])//(d*Q) for x in G}
    assert all(f[x]==d*int(x in C)+d*Q*Bp[x]+Rp[x] for x in G)
    assert all(Rp[add(x,c,p)]==Rp[x] and Bp[add(x,c,p)]==Bp[x] for x in G for c in C)
    E=sum(v*v for v in R.values());Ep=sum(v*v for v in Rp.values());assert Ep<=E
    supp=fourier_support(f,G,p);assert supp<=D
    gone=D-supp;j=len(gone)
    assert E>=Ep>=j*d*d
    # Exact norm average per orbit via sums of integer bin coefficients.
    seen=set()
    for y in gone:
        if y in seen:continue
        orbit={scale(a,y,p) for a in range(1,p)};assert orbit<=gone;seen|=orbit
        b=bins(Rp,y,p)
        b=[Fraction(z,n) for z in b]
        if any(y):
            assert norm_square(b)>=d*d
        else:
            assert abs(sum(b))>=d
    if E==j*d*d:
        for y in D:
            b=bins(Rp,y,p)
            expected=(-d,d) if abs(Q)==2 and y in gone else (-d,) if y in gone else (0,)
            assert Fraction(int_bin(b),n) in expected
        if abs(Q)>=3:assert all(Rp[x]==R.get(x,0) for x in G)
    return j,E,Ep

def fourier_grid_case(C,G,p,d,Q,f):
    r=len(fourier_support(f,G,p));n=len(C);M=len(G)
    R={x:centered(f[x]-d*int(x in C),d*Q) for x in G}
    E=sum(z*z for z in R.values())
    if r==0:assert E>=n*d*d
    if 0<r<n:
        assert E>=min(Fraction(M,r),d*d*(Fraction(M,r)-n),n*d*d)
        if all(z%d==0 for z in R.values()):assert E>=min(d*d*(Fraction(M,r)-n),n*d*d)
        else:assert E>=Fraction(M,r)
    return r,E

def galois_kernel_case(n,p,Dset,d,Q):
    G=words(p,n)
    # integer matrices from Galois-stable character projectors on the row-index group.
    N=len(G);assert d%N==0
    F=[[-d//N*int_bin([sum(dot(sub(x,y,p),eta,p)==a for eta in Dset) for a in range(p)]) for y in G] for x in G]
    K=[[0]*N for _ in G]
    S=[[d*int(i==j)+F[i][j]+d*Q*K[i][j] for j in range(N)] for i in range(N)]
    E=sum(x*x for row in F for x in row)
    assert rank(S)==N-len(Dset) and E==len(Dset)*d*d
    for eta in Dset:
        for row in S:
            assert zero_bin([sum(v for x,v in zip(G,row) if dot(x,eta,p)==a) for a in range(p)])
    return E

if __name__=='__main__':
    rng=Random(252565)
    lemma=0
    for p,m in [(2,3),(2,4),(3,2),(5,1)]:
        G=words(p,m);M=len(G)
        for _ in range(12):
            f={x:rng.choice([0,0,0,1,-1,2,-2,3]) for x in G}
            A=[[f[sub(x,y,p)] for y in G] for x in G]
            r=len(fourier_support(f,G,p));assert rank(A)==r
            for ell in (2,3,5,7):
                s=sum(v%ell!=0 for v in f.values())
                rp=rank(A,ell)
                if s:assert rp*s>=M and rp<=r
                else:assert rp==0
                lemma+=1

    C,G,D=oa(3);n=len(C)
    zero=(0,0,0,0)
    orbs=[];unseen=set(D)-{zero}
    while unseen:
        y=next(iter(unseen));orb={y,scale(2,y,3)};orbs.append(orb);unseen-=orb
    cases=variants=nonunit=0
    for i in range(len(orbs)+1):
        for includezero in (0,1):
            S=set().union(*orbs[:i]);S|=({zero} if includezero else set())
            for Q in (2,-2,3,-3,9,18,81):
                d=n
                U={x:int_bin([sum(dot(x,y,3)==a for y in S) for a in range(3)]) for x in G}
                R={x:-U[x] for x in G};B={}
                j,E,Ep=exact_orbit_check(C,G,D,3,d,Q,R,B)
                assert j==len(S) and E==len(S)*d*d
                cases+=1
                if abs(Q)==2:
                    Rp={x:U[x] for x in G};Bp={x:-(1 if Q>0 else -1)*int(x in C) for x in G}
                    j,E,Ep=exact_orbit_check(C,G,D,3,d,Q,Rp,Bp)
                    assert j==len(S) and E==len(S)*d*d
                    cases+=1
                # Noninvariant supplied representatives, same invariant actual X.
                x=G[1];R[x]+=d*Q;B[x]=-1
                j,E,Ep=exact_orbit_check(C,G,D,3,d,Q,R,B)
                assert j==len(S) and Ep==len(S)*d*d;variants+=1
    # Some nontrivial complex conjugate cancellations with a norm >1.
    y=next(iter(orbs[0])); reps=[];covered=set()
    for g in G:
        if g not in covered:
            orbit={add(g,c,3) for c in C};covered|=orbit;reps.append(g)
    for Q in (3,4,9,-3):
        d=n;rs={g:0 for g in reps};bs={g:0 for g in reps}
        groups=[[g for g in reps if dot(g,y,3)==a] for a in range(3)]
        rs[groups[0][0]]=-d
        # sum of coefficients in bucket 1 = -dQ, centered on 3 cells
        for i,g in enumerate(groups[1]):
            rs[g]=(-d*Q)//3 + int(i<((-d*Q)%3))
        bs[groups[1][0]]=1
        R={add(g,c,3):v for g,v in rs.items() for c in C}
        B={add(g,c,3):v for g,v in bs.items() for c in C}
        j,E,Ep=exact_orbit_check(C,G,D,3,d,Q,R,B)
        assert j>=2 and norm_square([Fraction(x,n) for x in bins(R,y,3)])>d*d
        nonunit+=1

    fs=0
    for d in (1,2,3,4,6,9):
        for Q in (2,3,4,9,-3):
            for amp in (1,d,d*Q):
                f={x:amp for x in G}
                r,E=fourier_grid_case(C,G,3,d,Q,f);assert r==1;fs+=1
            S=set(orbs[0]);f={x:int_bin([sum(dot(x,y,3)==a for y in S) for a in range(3)]) for x in G}
            r,E=fourier_grid_case(C,G,3,d,Q,f);assert r==2;fs+=1

    # Actual integral kernel vectors at low precision (matrix examples only).
    for d in (2,4,8,16):
        Q=d; S=[[d,1],[d*Q,d]];z=[1,-d]
        assert all(sum(a*b for a,b in zip(row,z))==0 for row in S)
        assert max(map(abs,z))>Q/2 and 1<d*d
        Q=d*d; S=[[d,1,0],[0,d,1],[-d*Q,0,d]];z=[1,-d,d*d]
        assert all(sum(a*b for a,b in zip(row,z))==0 for row in S)
        assert max(map(abs,z))>Q/2 and 2<d*d
    gc=0
    for p,m in [(2,3),(3,2),(5,1)]:
        G0=words(p,m);n0=len(G0);y=G0[-1];S={scale(a,y,p) for a in range(1,p)}
        for Q in (2,3,n0):
            assert galois_kernel_case(m,p,S,n0,Q)==len(S)*n0*n0;gc+=1
    print(f'PASS: {lemma} modular uncertainty/rank checks; {cases} exact invariant Fourier minima across moduli; {variants} noninvariant supplied residue variants; {nonunit} complex nonunit Galois cancellation cases.')
    print(f'PASS: {fs} unrestricted Fourier-sparsity grid checks, 8 low-precision matrix kernel-height examples, {gc} exact character-kernel equality checks.')

    # A genuine full OA over the field of four elements, represented as binary
    # additive coordinates. Multiplication by a root of X^2+X+1 is two(a).
    def two(a):
        z=a<<1
        return z^7 if z&4 else z
    def binary_tuple(a):return (a&1,a>>1)
    def unpack(v):return tuple(b for a in v for b in binary_tuple(a))
    C4={unpack((a,b,a^b,a^two(b))) for a,b in product(range(4),repeat=2)}
    G4=words(2,8);D4={y for y in G4 if all(dot(y,x,2)==0 for x in C4)}
    assert len(C4)==len(D4)==16
    from itertools import combinations
    for I in combinations(range(4),2):
        jj=[a for i in I for a in [2*i,2*i+1]]
        assert len({tuple(x[a] for a in jj) for x in C4})==16
        assert len({tuple(x[a] for a in jj) for x in D4})==16
    wc=0
    for j in (1,2,7,16):
        S=set(sorted(D4)[:j])
        U={x:sum((-1)**dot(x,y,2) for y in S) for x in G4}
        for Q in (2,3,16):
            R={x:-U[x] for x in G4}
            rankloss,E,Ep=exact_orbit_check(C4,G4,D4,2,16,Q,R,{})
            assert rankloss==j and E==j*16*16
            wc+=1
    # Smaller denominator due to additive-subgroup size dividing the spectrum.
    S={tuple(0 for _ in range(8)),next(y for y in D4 if any(y))}
    R={x:-sum((-1)**dot(x,y,2) for y in S)//2 for x in G4}
    for Q in (2,8):
        j,E,Ep=exact_orbit_check(C4,G4,D4,2,8,Q,R,{})
        assert j==2 and E==128;wc+=1
    print(f"PASS: {wc} characteristic-2 complete GF4-array minima including a smaller-denominator additive subgroup and matched modulus.")
