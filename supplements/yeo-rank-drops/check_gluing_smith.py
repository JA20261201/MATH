"""Exact deterministic checks; Python 3 standard library, not a formal proof."""
from itertools import combinations
from math import gcd
from random import Random

def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def mm(a,b):return [[dot(x,y) for y in zip(*b)] for x in a]
def bez(a,b):
    if b==0:return abs(a),int(a>0)-int(a<0),0
    g,s,t=bez(b,a%b)
    return g,t,s-(a//b)*t

def kernel(m):
    """Intersect a primitive lattice with one integral equation at a time.
    Columns are changed by determinant-one extended-gcd matrices."""
    cols=eye(len(m))
    for row in m:
        nz=next((j for j,v in enumerate(cols) if dot(row,v)),None)
        if nz is None:continue
        cols[0],cols[nz]=cols[nz],cols[0]
        for j in range(1,len(cols)):
            a,b=dot(row,cols[0]),dot(row,cols[j])
            if not b:continue
            g,s,t=bez(a,b)
            u,v=cols[0],cols[j]
            cols[0]=[s*x+t*y for x,y in zip(u,v)]
            cols[j]=[-(b//g)*x+(a//g)*y for x,y in zip(u,v)]
        cols.pop(0)
    return cols

def det(a):
    n=len(a)
    if not n:return 1
    a=[r[:] for r in a]; sign=prev=1
    for k in range(n-1):
        if a[k][k]==0:
            j=next((i for i in range(k+1,n) if a[i][k]),None)
            if j is None:return 0
            a[k],a[j]=a[j],a[k];sign=-sign
        for i in range(k+1,n):
            for j in range(k+1,n):
                v=a[i][j]*a[k][k]-a[i][k]*a[k][j]
                assert v%prev==0
                a[i][j]=v//prev
        prev=a[k][k]
    return sign*a[-1][-1]

def smith(cols,n):
    """Saturation quotient via gcds of minors, without any gluing formula."""
    out=[];prev=1
    for t in range(1,len(cols)+1):
        g=0
        for cs in combinations(cols,t):
            for rs in combinations(range(n),t):
                g=gcd(g,det([[c[i] for i in rs] for c in cs]))
                if g==prev:break
            if g==prev:break
        assert g and g%prev==0
        out.append(g//prev);prev=g
    return out

def factors(m):
    out={};k=2
    while k*k<=m:
        while not m%k:out[k]=out.get(k,0)+1;m//=k
        k+=1
    if m>1:out[m]=1
    return out

def blocks(ms):
    n=sum(map(len,ms));a=[[0]*n for _ in range(n)];k=0
    for m in ms:
        for i,r in enumerate(m):a[k+i][k:k+len(m)]=r
        k+=len(m)
    return a

def extremal(lam,s,d):
    ms=[]
    for j,m in enumerate(lam):
        n=m+(j<s);b=[[int(i==k+1) for k in range(n)] for i in range(n)]
        if j<s:b[-1][-1]=-d
        ms.append(b)
    ms += [[[-d]]] * max(s-len(lam),0)
    return blocks(ms)

def audit(a,d,pmax,ext=None):
    n=len(a);ap=eye(n);c=[r[:] for r in a]
    for i in range(n):c[i][i]+=d
    left=kernel(c);s=len(left);last=1;h=[];f=factors(abs(d));stories=[]
    for p in range(1,pmax+1):
        ap=mm(ap,a);k=kernel(ap);h.append(len(k)-sum(h))
        v=smith(k+left,n)
        g=1
        for e in v:g*=e
        assert g%last==0 and abs(d)**min(s,h[-1])%(g//last)==0
        last=g
        vfs=[factors(e) for e in v]
        for ell in set(f).union(*(set(fs) for fs in vfs)):
            ex=sorted([fs.get(ell,0) for fs in vfs],reverse=True)
            for t in range(1,len(ex)+1):
                assert sum(ex[:t])<=f.get(ell,0)*sum(min(t,s,r) for r in h)
        if ext is not None:
            expect=sorted(abs(d)**min(p,m) for m in ext[:s])
            assert [v0 for v0 in v if v0>1]==[w for w in expect if w>1]
        stories.append(tuple(x for x in v if x>1))
    return stories

def main():
    rng=Random(20261229);ext=other=depths=nontrivial=0
    shifts=[-3,-1,1,2,3,4,6]
    for d in shifts:
        for lam in [(),(1,),(2,),(3,),(1,1),(2,1),(3,1),(2,2),(2,1,1)]:
            for s in range(3):
                checks=audit(extremal(lam,s,d),d,4,lam);ext+=1;depths+=len(checks)
        for _ in range(24):
            m=rng.randint(1,3);s=rng.randint(1,2);n=m+s
            a=[[0]*n for i in range(n)]
            for i in range(n):
                if i>=m:a[i][i]=-d
                for j in range(i+1,n):a[i][j]=rng.randint(-4,4)
            checks=audit(a,d,4);other+=1;depths+=len(checks)
            nontrivial+=sum(bool(x) for x in checks)
    # Basis for example (u/2,v/2) with u=v mod 2: e_i=(e_i,e_i)/2, f_i=(0,e_i).
    counter=[[0,2,0,0],[0,0,0,0],[-1,-1,-2,0],[0,-1,0,-2]]
    assert audit(counter,2,2)[-1]==(2,2)
    # Concrete strict improvement (previous global exponent 5, exact one 4).
    assert audit(extremal((4,1,1),2,2),2,3,(4,1,1))[-1]==(2,8)
    print(f"{ext} extremal and {other} mixed matrices, {depths} depths; "
          f"{nontrivial} nontrivial mixed groups; two targeted examples passed.")
if __name__=="__main__":main()

