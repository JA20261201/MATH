"""Exact, dependency-free finite endgame for t=2, energy <=8, 8 | gcd(P,Q).
The written proof reduces arbitrary approximants to the seven common primitive
kernel lines checked here. No finite enumeration of heights B or sizes P,Q.
"""
from itertools import product, combinations
from math import gcd, isqrt

from check_output_escape import forms, wedge, rank

T = [tuple(wedge(a,b)) for a,b in forms(2)]
def norm2(a): return sum(x*x for x in a)
def contraction(v):
    return tuple(tuple(sum(v[i]*a[4*i+j] for i in range(4)) for j in range(4)) for a in T)
def mask(a): return sum(1<<i for i,x in enumerate(a) if x)
def support(a): return mask(a).bit_count()
def primitive(b):
    g = gcd(*b)
    if not g: return b
    b = tuple(x//g for x in b)
    return b if next(x for x in b if x)>0 else tuple(-x for x in b)

def lines():
    """Check integer cofactor norm and n-row coverage deductions, exactly."""
    out=set()
    for n in range(3,9):
        lim=18//(n-2)
        for b in product(range(-isqrt(lim),isqrt(lim)+1), repeat=4):
            if not 0<norm2(b)<=lim: continue
            H=contraction(b); nz=tuple(sum(x%8 != 0 for x in h) for h in H)
            if sum(nz)>n: continue
            if n==3 and max(nz)>1: continue # three output slices, one row each
            assert n>=5, (n,b,H)
            assert all(abs(x)<8 for h in H for x in h)
            v=primitive(b)
            if n+support(v)-1>8: continue
            out.add(v)
    expected={(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),
              (1,0,1,0),(0,1,0,1),(1,0,0,1)}
    assert out==expected, (out-expected, expected-out)
    return sorted(out)

def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])
           -a[1]*(b[0]*c[2]-b[2]*c[0])
           +a[2]*(b[0]*c[1]-b[1]*c[0]))
def det4(a,b,c,d):
    return sum((-1 if j%2 else 1)*a[j]*det3(
             tuple(b[k] for k in range(4) if k!=j),
             tuple(c[k] for k in range(4) if k!=j),
             tuple(d[k] for k in range(4) if k!=j)) for j in range(4))
def minors4(rows):
    return (det4(*q) for q in combinations([r for r in rows if any(r)],4))
def colrows(slices,H,transpose=False):
    def idx(i,j):return 3*j+i if transpose else 3*i+j
    sign=-1 if transpose else 1
    return [tuple(A[idx(i,j)] for i in range(3))+(sign*h[j],)
            for A,h in zip(slices,H) for j in range(3)]
def slices(weights, needed, cap):
    """All integer 3x3 matrices with weighted energy <= cap and specified
    row/column support; weights are exact squared norms of disjoint basis."""
    result=[[] for _ in range(cap+1)]
    for k in range(1,min(cap,9)+1):
        for pos in combinations(range(9),k):
            if not all(any(p//3==i for p in pos) and any(p%3==i for p in pos)
                       for i in needed):continue
            w=tuple(weights[p//3]*weights[p%3] for p in pos)
            if sum(w)>cap:continue
            for mags in product((1,2),repeat=k):
                E=sum(a*x*x for a,x in zip(w,mags))
                if E>cap:continue
                for signs in product((1,-1),repeat=k):
                    a=[0]*9
                    for p,x,s in zip(pos,mags,signs):a[p]=x*s
                    result[E].append((tuple(a),mask(a)))
    return result
def pair_plane(a,b):
    """Determine span of two projected integer vectors. Returns pivot data."""
    if not any(a):a,b=b,a
    if not any(a):return None
    p=next(i for i,x in enumerate(a) if x)
    q=next((j for j in range(len(a)) if a[p]*b[j]!=b[p]*a[j]),None)
    if q is None: return None # dependent pair: rank of triple automatically <=2
    return p,q,a[p]*b[q]-b[p]*a[q]
def in_plane(a,b,c,pqd):
    if pqd is None:return True
    p,q,D=pqd; x=c[p]*b[q]-b[p]*c[q]; y=a[p]*c[q]-c[p]*a[q]
    return all(D*z==x*u+y*v for z,u,v in zip(c,a,b))
def check_line(v):
    # Drop a coordinate with v[p]=1; the remaining 3 coordinate vectors
    # plus v form an integral basis, determinant +/-1.
    p=next(i for i,x in enumerate(v) if x); assert v[p]==1
    J=tuple(i for i in range(4) if i!=p)
    wt=tuple(1+v[i]**2 for i in J)
    H=contraction(v)
    zero=[k for k,h in enumerate(H) if not any(h)]
    assert len(zero)==1
    m=zero[0]; I=[k for k in range(4) if k!=m]
    # 3x3 compression loses no information for rows/columns annihilating v.
    Am=tuple(T[m][4*i+j] for i in J for j in J)
    h=[tuple(H[k][j] for j in J) for k in I]
    g3=[abs(det3(*a)) for a in combinations(h,3)]
    assert g3[0] in (1,2)
    need=[{i for i,x in enumerate(a) if x} for a in h]
    lists=[slices(wt,R,8) for R in need]
    amin=[next(i for i,x in enumerate(L) if x) for L in lists]
    # Coordinate-kernel case: the 4-minor square-sum bound <64 proves
    # exact output span; thus we may filter by rank of projection away
    # from A_m. Noncoordinate case instead test output minors mod8.
    coord=support(v)==1
    if coord:
        assert norm2(Am)==2
        idx=next(i for i,x in enumerate(Am) if x); assert abs(Am[idx])==1
        def project(a):
            return tuple(x-a[idx]*Am[idx]*y for x,y in zip(a,Am))
    else:
        # row/column support of A_m must be contained in D (written minor proof)
        # We may instead check actual mod8 minors; this is small due weights.
        def project(a):return a
    lists=[[[ (a,ms,project(a)) for a,ms in L] for L in F] for F in lists]
    tried=joint=output_ok=input1_ok=0
    for i in range(amin[0],9-amin[1]-amin[2]):
        for j in range(amin[1],9-i-amin[2]):
            Cs=[z for k in range(amin[2],9-i-j) for z in lists[2][k]]
            for a,ma,pa in lists[0][i]:
                # Global sign of D does not affect any determinant test.
                if next(x for x in a if x)<0:continue
                for b,mb,pb in lists[1][j]:
                    pd=pair_plane(pa,pb) if coord else None
                    for c,mc,pc in Cs:
                        tried+=1
                        if coord:
                            if mask(Am)&~(ma|mb|mc):continue
                            if not in_plane(pa,pb,pc,pd):continue
                        else:
                            if any(x%8 for x in minors4(zip(a,b,c,Am))):continue
                        joint+=1
                        # Residual output rank exactly three.
                        if rank([a,b,c])!=3:continue
                        output_ok+=1
                        A=(a,b,c)
                        if any(x%8 for x in minors4(colrows(A,h))):continue
                        input1_ok+=1
                        if any(x%8 for x in minors4(colrows(A,h,True))):continue
                        raise AssertionError((v,A))
    print(f"v={v}: {tried} sign-normalized integer triples, {joint} output candidates, {output_ok} rank-3; after input 1: {input1_ok}; survivors 0",flush=True)

def upper():
    pairs=[((0,1,0,0),(-1,0,0,0)),((0,0,1,0),(0,0,0,1)),
           ((-1,0,1,0),(0,-1,0,1)),((0,-1,1,0),(-1,0,0,2))]
    def sq(a):return tuple(x*y for x in a for y in a)
    def change(rows):
        a,b,c,d=rows
        return (a,b,c,tuple(z-x-y for x,y,z in zip(a,b,d)))
    D=change([sq(a) for a,b in pairs]); W=change([tuple(wedge(a,b)) for a,b in pairs])
    B=change([tuple(-x for x in sq(b)) for a,b in pairs])
    assert W==tuple(T)
    assert tuple(sum(map(norm2,R)) for R in (D,W,B))==(8,32,23)
    for Q in [1,2,4,8,16,400]:
        X=change([tuple((ai-Q*bi)*(aj+Q*bj) for ai,bi in zip(a,b)
                    for aj,bj in zip(a,b)) for a,b in pairs])
        assert X==tuple(tuple(d+Q*t+Q*Q*b for d,t,b in zip(*z)) for z in zip(D,W,B))
        assert rank(X)==4
    print("Explicit upper: energy (8,32,23), exact identities and output rank 4.")
if __name__=='__main__':
    upper()
    for v in lines():check_line(v)
