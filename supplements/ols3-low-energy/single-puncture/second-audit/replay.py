#!/usr/bin/env python3
"""Rebuilt exact puncture certificates after scratch loss.
Python standard library only. All proofs use integers, not sampled moduli.
The matrix search records integer unit-pivot charts; a second independent
Schur-complement/Bareiss routine verifies the selected original minors.
"""
from itertools import product, combinations
from fractions import Fraction
from collections import Counter
from pathlib import Path
import json

GRID=list(product(range(3),repeat=4))
FORMS=((1,0),(0,1),(1,1),(1,2))
def flat(v):return ((v[0]*3+v[1])*3+v[2])*3+v[3]
CODE=[flat((a,b,(a+b)%3,(a+2*b)%3)) for a,b in product(range(3),repeat=2)]
def lab(i,j,x,y):
    a,b=FORMS[i];c,d=FORMS[j];inv=pow((a*d-b*c)%3,-1,3)
    return 3*((inv*(d*x-b*y))%3)+(inv*(-c*x+a*y))%3
def labels(p,k):
    z=GRID[p];i,j=(h for h in (1,2,3) if h!=k)
    return lab(0,k,z[0],z[k]),lab(i,j,z[i],z[j])
def census(deleted,e):
    cells=[p for p in range(81) if all(sum(x==y for x,y in zip(GRID[p],GRID[q]))<=1 for q in deleted)]
    assert len(cells)==(48 if len(deleted)==1 else 27)
    tables=[{p:labels(p,k) for p in cells} for k in (1,2,3)]
    banned={CODE.index(p) for p in deleted}
    assert all(not (set(v)&banned) for tab in tables for v in tab.values())
    supports=list(combinations(cells,e));counts=[len(supports)]
    for tab in tables:
        supports=[s for s in supports if len(set(sum((tab[p] for p in s),())))==2*e]
        counts.append(len(supports))
    print('Cut census',deleted,'energy',e,counts,'survivors',supports)
    return counts,supports

def pencil(x,omitted):
    """Define each F_h in the natural basis, then the two block differences."""
    slots=[i for i in range(4) if i!=omitted]
    fs=[]
    for h in range(3):
        rows=[]
        for row in product(range(3),repeat=3):
            rr=[]
            for free,o,old in product(range(3),repeat=3):
                if row[h]!=free:rr.append(0);continue
                z=[0]*4;z[omitted]=o
                for j,ix in enumerate(slots):z[ix]=old if j==h else row[j]
                rr.append(x.get(flat(z),0))
            rows.append(rr)
        fs.append(rows)
    zz=[0]*27
    return [fs[0][j]+[-v for v in fs[1][j]]+zz for j in range(27)]+[zz+fs[1][j]+[-v for v in fs[2][j]] for j in range(27)]

def chart(A,L):
    """Unimodular integer pivoting, applying identical operations to L."""
    n=len(A);m=len(A[0]);records=[]
    for i in range(min(n,m)):
        hit=next(((r,c) for r in range(i,n) for c in range(i,m) if abs(A[r][c])==1),None)
        if hit is None:break
        r,c=hit;sg=A[r][c];records.append((r,c,sg))
        for M in (A,L):
            M[r],M[i]=M[i],M[r]
            for row in M:row[c],row[i]=row[i],row[c]
            if sg==-1:M[i]=[-z for z in M[i]]
        for r in range(n):
            if r==i:continue
            a=A[r][i]
            if a:
                for M in (A,L):M[r]=[x-a*y for x,y in zip(M[r],M[i])]
        for c in range(m):
            if c==i:continue
            a=A[i][c]
            if a:
                for M in (A,L):
                    for row in M:row[c]-=a*row[i]
    k=len(records)
    assert all(A[r][c]==int(r==c) for r in range(n) for c in range(m) if min(r,c)<k)
    return records

def sub(M,I,J):return [[M[i][j] for j in J] for i in I]
def unitperm(n,m,steps):
    r=list(range(n));c=list(range(m))
    for k,(i,j,s) in enumerate(steps):
        assert k<=i<n and k<=j<m and s in (-1,1)
        r[k],r[i]=r[i],r[k];c[k],c[j]=c[j],c[k]
    return r,c
def det(M):
    """Exact Bareiss determinant of selected original submatrix."""
    a=[r[:] for r in M];n=len(a);sign=1;last=1
    for k in range(n-1):
        i=next((i for i in range(k,n) if a[i][k]),None)
        if i is None:return 0
        if i!=k:a[i],a[k]=a[k],a[i];sign=-sign
        p=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                v,r=divmod(a[i][j]*p-a[i][k]*a[k][j],last);assert r==0;a[i][j]=v
            a[i][k]=0
        last=p
    return sign*a[-1][-1]
def inverse(M):
    n=len(M);a=[[Fraction(z) for z in r]+[Fraction(i==j) for j in range(n)] for i,r in enumerate(M)]
    for k in range(n):
        i=next(i for i in range(k,n) if a[i][k])
        a[i],a[k]=a[k],a[i];v=a[k][k];a[k]=[z/v for z in a[k]]
        for i in range(n):
            if i!=k and a[i][k]:
                v=a[i][k];a[i]=[x-v*y for x,y in zip(a[i],a[k])]
    assert all(a[i][j]==int(i==j) for i in range(n) for j in range(n))
    U=[r[n:] for r in a]
    assert all(z.denominator==1 for r in U for z in r)
    return [[int(z) for z in r] for r in U]
def mm(A,B):
    bt=list(zip(*B));return [[sum(x*y for x,y in zip(a,b)) for b in bt] for a in A]
def plus(*args):return [[sum(x[i][j] for x in args) for j in range(len(args[0][0]))] for i in range(len(args[0]))]
def neg(A):return [[-z for z in r] for r in A]
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def schur_verify(A,L,ca,cd):
    d=len(ca);t=len(cd)
    I,J=unitperm(54,81,ca);R,C=I[:d],J[:d];Rb,Cb=I[d:],J[d:]
    A00,A01,A10,A11=sub(A,R,C),sub(A,R,Cb),sub(A,Rb,C),sub(A,Rb,Cb)
    sa=det(A00);assert abs(sa)==1
    W=inverse(A00);assert mm(W,A00)==ident(d) and mm(A00,W)==ident(d)
    U=mm(W,A01);V=mm(A10,W)
    assert mm(V,A01)==A11
    L00,L01,L10,L11=sub(L,R,C),sub(L,R,Cb),sub(L,Rb,C),sub(L,Rb,Cb)
    D=plus(L11,neg(mm(V,L01)),neg(mm(L10,U)),mm(mm(V,L00),U))
    Dr,Dc=unitperm(54-d,81-d,cd)
    sd=det(sub(D,Dr[:t],Dc[:t]));assert abs(sd)==1
    return sa,sd

def pencil_certificates(deleted,supports,t_expected):
    S={p:1 for p in CODE if p not in deleted};out=[];dist=Counter()
    for s in supports:
        # The candidate triples have a constant slot; use that omitted slot.
        omitted,=tuple(i for i in range(4) if len({GRID[p][i] for p in s})==1)
        L=pencil(S,omitted)
        for sg in product((-1,1),repeat=3):
            A=pencil(dict(zip(s,sg)),omitted);AA=[r[:] for r in A];LL=[r[:] for r in L]
            ca=chart(AA,LL);d=len(ca);assert d==24
            assert all(AA[i][j]==int(i==j and i<d) for i in range(54) for j in range(81))
            D=[r[d:] for r in LL[d:]];cd=chart(D,[[0]*(81-d) for _ in range(54-d)]);t=len(cd)
            assert t==t_expected
            # Different verification path using original submatrices, not
            # merely repeating the chart's row operations.
            sa,sd=schur_verify(A,L,ca,cd);dist[omitted,sa,sd]+=1
            out.append(dict(deleted=deleted,support=s,signs=sg,omitted=omitted,A=ca,D=cd,det_A=sa,det_D=sd))
            print('Verified',deleted,s,sg,'omitted',omitted,'units',d,t,'minor signs',sa,sd)
    assert len(out)==8*len(supports)
    print('PASS',len(out),'unit certificates; rank',24+t_expected,'all Q>=2; exact determinant sign distribution',sorted(dist.items()))
    return out

# Independent all-Q upper witness's symbolic first-order quotient.
def upper():
    Z=(0,0,0,0);one=(1,0,0,0);A=(0,0,1,0);B=(0,1,0,0);AB=(0,0,0,1)
    def neg(v):return tuple(-x for x in v)
    def add(x,y):return tuple(a+b for a,b in zip(x,y))
    def mul(x,y):
        z=[0]*4
        for i,a in enumerate(x):
            for j,b in enumerate(y):
                da=i//2+j//2;db=i%2+j%2;v=a*b
                if da>=2:continue
                if db==2:z[2*da]-=v;z[2*da+1]+=v
                else:z[2*da+db]+=v
        return tuple(z)
    def jet(x,y):
        a,b=x;c,d=y
        return mul(a,c),add(mul(a,d),mul(b,c))
    zs=(add(B,neg(one)),A,one,neg(B));twos=(A,B,add(AB,neg(A)),neg(AB))
    v=[[(Z,h),(one,Z),(u,Z)] for h,u in zip(zs,twos)]
    R={43:-1,50:1,52:-1,67:1}
    for p,z in enumerate(GRID):
        w=(one,Z)
        for i,h in enumerate(z):w=jet(w,v[i][h])
        c,d=w[0][2],w[1][2]
        assert (c,d)==(R.get(p,0),int(p in CODE and p not in (0,62)))
        assert (c,d+int(p==62))==(R.get(p,0),int(p in CODE and p!=0))
        assert (c,d+int(p==0))==(R.get(p,0),int(p in CODE and p!=62))
    assert sum(v*v for v in R.values())==4
    print('PASS 81 symbolic first-order truncated-ring congruences; upper one/two deletion energy4.')

def main():
    a,s=census((0,),3);assert a==[17296,1248,192,8]
    assert s==[(13,46,61),(16,38,66),(17,34,78),(22,39,59),(23,51,73),(26,32,65),(35,37,48),(58,69,74)]
    f,u=census((0,),4);assert f==[194580,456,14,0] and not u
    b,t=census((31,62),3);assert b==[2925,96,10,2] and t==[(16,38,66),(23,51,73)]
    certs=pencil_certificates((0,),s,18)+pencil_certificates((31,62),t,10)
    assert len(certs)==80
    Path(__file__).with_name('unit_certificates.json').write_text(json.dumps(certs,separators=(',',':'))+'\n')
    upper()
    print('PASS complete rebuilt punctured thresholds; all integer Q>=2; not a Lean replay.')
if __name__=='__main__':main()
