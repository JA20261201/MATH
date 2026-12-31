#!/usr/bin/env python3
"""Independent exact physical-coordinate audit. Python 3.10+, stdlib only.
Run without arguments to cover every one of the 49,152 labeled candidates.
--quick covers one of 24 axis permutations. Never scans arbitrary lifts.
"""
import argparse, itertools, math
from collections import Counter

P = list(itertools.product(range(4), repeat=3))
core = [16*i + 4*j + k for i,j,k in P if min(i,j,k)>0]
characters = [tuple(1-2*((i&x).bit_count() % 2) for x in range(4)) for i in range(4)]
sg = list(itertools.product((-1,1),repeat=3))
Tcore = [int(i^j^k==0) for i,j,k in itertools.product(range(1,4),repeat=3)]
# Each entry of this 9x9 matrix is a signed core coordinate or zero.
wedge = []
for rb,row in itertools.product(range(3),repeat=2):
    r=[]
    for cb,col in itertools.product(range(3),repeat=2):
        if rb==cb: r.append(0); continue
        m=3-rb-cb
        sign=1 if (cb-rb)%3 ==1 else -1
        r.append(sign*(1+9*m+3*row+col))
    wedge.append(r)

def K(d):
    return [[0 if j==0 else (d[j-1] if j>0 else -d[-j-1]) for j in row] for row in wedge]
KT=K(Tcore)

def det(a):
    """Bareiss, with integral divisions."""
    a=[r[:] for r in a]; n=len(a); s=1; p=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None: return 0
        if j!=i: a[j],a[i]=a[i],a[j]; s=-s
        q=a[i][i]
        for j in range(i+1,n):
            f=a[j][i]
            for k in range(i+1,n): a[j][k]=(a[j][k]*q-f*a[i][k])//p
        p=q
    return s*a[-1][-1]

def echelonQ(a):
    """Fraction-free row elimination with gcd reduction."""
    a=[list(r) for r in a]; piv=[]; i=0
    for c in range(len(a[0])):
        j=next((j for j in range(i,len(a)) if a[j][c]),None)
        if j is None: continue
        a[i],a[j]=a[j],a[i]
        for j in range(i+1,len(a)):
            if a[j][c]:
                g=math.gcd(a[i][c],a[j][c])
                h=a[i][c]//g; t=a[j][c]//g
                a[j]=[h*x-t*y for x,y in zip(a[j],a[i])]
                g=math.gcd(*a[j])
                if g>1: a[j]=[z//g for z in a[j]]
        piv.append(c); i+=1
        if i==len(a): break
    return a[:i],piv

def rankQ(a): return len(echelonQ(a)[1])

def primitive_kernel(a):
    rows,pivs=echelonQ(a)
    if len(pivs)!=8: return len(pivs),None
    f=next(j for j in range(9) if j not in pivs); v=[int(j==f) for j in range(9)]
    for c,r in reversed(list(zip(pivs,rows))):
        t=-sum(x*y for x,y in zip(r,v))
        g=math.gcd(r[c],t); mult=r[c]//g
        v=[x*mult for x in v]; v[c]=t//g
    g=math.gcd(*v); return 8,[x//g for x in v]

def gradient_gcd(k,right):
    # adj(K) = h * right * left^t at corank one. Obtain h from
    # a single physical 8-minor and the primitive kernel generators.
    n,left=primitive_kernel(zip(*k)); assert n==8
    i=next(j for j,x in enumerate(left) if x);j=next(j for j,x in enumerate(right) if x)
    cofactor=(-1)**(i+j)*det([[k[a][b] for b in range(9) if b!=j] for a in range(9) if a!=i])
    h,rem=divmod(cofactor,left[i]*right[j]); assert h and not rem
    grad=[0]*27
    for a,r in enumerate(wedge):
        if left[a]:
            for b,e in enumerate(r):
                if e: grad[abs(e)-1]+=h*(1 if e>0 else -1)*left[a]*right[b]
    return math.gcd(*grad)

def adj3(A):
    return [[(-1)**(i+j)*det([[A[h][k] for k in range(3) if k!=i]
                  for h in range(3) if h!=j]) for j in range(3)] for i in range(3)]
def mm(a,b):
    return [[sum(x*y for x,y in zip(r,s)) for s in zip(*b)] for r in a]
def quartic_witness(coreY,mod):
    # Any nonzero commutation entry modulo mod obstructs border rank 3.
    for mode in range(3):
        sl=[]
        for i in range(3):
            mat=[]
            for j in range(3):
                row=[]
                for k in range(3):
                    t=(i,j,k); t=t[mode:]+t[:mode];row.append(coreY[9*t[0]+3*t[1]+t[2]])
                mat.append(row)
            sl.append(mat)
        for i in range(3):
            A,B,C=sl[i],sl[(i+1)%3],sl[(i+2)%3]; U=adj3(A)
            X=mm(mm(B,U),C);Y=mm(mm(C,U),B)
            if any((x-y)%mod for r,t in zip(X,Y) for x,y in zip(r,t)): return True
    return False

def mod2null(a):
    rows=[sum((z&1)<<j for j,z in enumerate(r)) for r in a]; piv=[]
    for c in range(9):
        i=len(piv)
        j=next((j for j in range(i,9) if rows[j]>>c&1),None)
        if j is None: continue
        rows[i],rows[j]=rows[j],rows[i]
        for j in range(9):
            if j!=i and rows[j]>>c&1: rows[j]^=rows[i]
        piv.append(c)
    if len(piv)!=8: return len(piv),0
    f=next(c for c in range(9) if c not in piv)
    return 8,(1<<f)|sum((1<<p) for p,r in zip(piv,rows) if r>>f&1)

def all_first_derivatives_even(k):
    # If rank is 8, adj(k) is a rank one outer product over F2; check
    # tr(adj(k)K(e_j)) for all 27 independent integer perturbations.
    r,v=mod2null(k)
    if r<8: return True
    assert r==8
    r,w=mod2null(zip(*k)); assert r==8
    coeffs=[0]*27
    for i,row in enumerate(wedge):
        if w>>i&1:
            for j,n in enumerate(row):
                if n and v>>j&1: coeffs[abs(n)-1]^=1
    return not any(coeffs)

BASE=2**32
def coeffs(k):
    # Per-column norms of K(D) and K(T) are at most sqrt(24)<5 and
    # sqrt(6)<3. Each coefficient is bounded by (5+3)^9 < BASE/2.
    a=det([[x+BASE*y for x,y in zip(r,s)] for r,s in zip(k,KT)])
    low=[]
    for _ in range(3):
        c=(a+BASE//2)%BASE-BASE//2; low.append(c); a=(a-c)//BASE
    return low

def svrankone(a,b,c,u,e,Q):
    # Here all free terms have first label b. Full verification of the
    # physical slice used in the four-term construction. Independent of
    # the value of that free term once it is killed.
    d=2*e[0]-Q; m=math.gcd(2,Q)
    v=[((u[i]-a[i])*Q+(c[i]-a[i])*d)//(2*m) for i in range(1,4)]
    assert math.gcd(*v)==1
    assert sum(v[i-1]*b[i] for i in range(1,4))==0
    A=[]
    for j in range(1,4):
        row=[]
        for k in range(1,4):
            # Contract twice the physical P+QT slice; the free part
            # vanishes. P alone can be half-integral.
            double=sum(v[i-1]*(e[0]*u[i]*a[j]*a[k]+e[1]*b[i]*u[j]*b[k]+e[2]*c[i]*c[j]*u[k]+2*Q*(i^j^k==0)) for i in range(1,4))
            assert double%2==0
            value=double//2
            assert value*2*m == d*c[j]*(2*e[2]*u[k]+Q*c[k])+Q*Q*u[j]*u[k]
            assert math.gcd(value,Q)==1; row.append(value)
        A.append(row)
    inv=pow(A[0][0],-1,Q*Q)
    N=[[A[i][0]*A[0][j]*inv for j in range(3)] for i in range(3)]
    assert rankQ(N)==1
    assert all((A[i][j]-N[i][j])%(Q*Q)==0 for i,j in itertools.product(range(3),repeat=2))

def classify(f):
    F=[sum(z*(1-2*((i&m).bit_count()%2)) for i,z in enumerate(f)) for m in range(8)]
    nz={m for m,z in enumerate(F) if z}; a,b=F[2],F[5]
    if a and b: group='two'
    elif not(a or b): group='zero'
    elif nz in ({1,2,4,7},{0,3,5,6}): group='single_bad'
    else:
        # The nonzero free entries have a common factor in at least
        # one of the three slots (same bit value in all indices).
        assert any(len({(j>>k)&1 for j in nz})==1 for k in range(3))
        group='single_good'
    return F,group

def main(quick=False):
    tables=[tuple(1-2*((v>>i)&1) for i in range(8)) for v in range(256)]
    table_data=[classify(f) for f in tables]
    g0=Counter(g for F,g in table_data)
    assert g0=={'two':152,'zero':36,'single_bad':16,'single_good':52}
    print('Boolean profiles',dict(sorted(g0.items())),flush=True)
    labels=list(itertools.permutations(characters))
    if quick: labels=labels[:1]
    counts=Counter(); seen=set(); boundary=Counter(); pairs=Counter(); upper_tests=0; g2={}; gg={}; q16=0
    fibers=[]
    for m in range(3):
        for y,z in itertools.product(range(4),repeat=2):
            qq=[]
            for x in range(4):
                w=[y,z];w.insert(m,x);qq.append(16*w[0]+4*w[1]+w[2])
            fibers.append((m,y,z,qq))
    for a,b,c,u in labels:
        ch=(a,b,c)
        # A Walsh bit 1 is the value -1 of the corresponding ratio.
        bits=[int(b[x]*c[x]<0)+2*int(a[y]*c[y]<0)+4*int(a[z]*b[z]<0) for x,y,z in P]
        car=[b[x]*a[y]*a[z] for x,y,z in P]
        free=[[f[j]*s for j,s in zip(bits,car)] for f in tables]
        for e in sg:
            lead=[e[0]*u[x]*a[y]*a[z]+e[1]*b[x]*u[y]*b[z]+e[2]*c[x]*c[y]*u[z] for x,y,z in P]
            for Q in (2,3,4,8,15,24,48,64,65,72,81,128,251):
                svrankone(a,b,c,u,e,Q); upper_tests+=1
            for rem,(F,group) in zip(free,table_data):
                arr=tuple((x+y)//2 for x,y in zip(lead,rem));assert max(map(abs,arr))<=2
                assert sum(x*x for x in arr)==64
                key=bytes(x+2 for x in arr); assert key not in seen; seen.add(key)
                for m,i,j,idx in fibers:
                    w=[arr[l] for l in idx]
                    assert sum(x*y for x,y in zip(w,ch[m]))==0
                    assert sum(x*y for x,y in zip(w,u))==2*e[m]*ch[m][i]*ch[m][j]
                coreD=[arr[j] for j in core]; k=K(coreD); r,v=primitive_kernel(k)
                constant,linear,quadratic=coeffs(k)
                assert constant==0
                if group=='two':
                    assert r==8 and abs(linear)==4*abs(F[2]*F[5])
                    l=abs(linear); h=gradient_gcd(k,v); assert h==l//2
                    g2[l]=math.gcd(g2.get(l,0),quadratic); gg[l]=math.gcd(gg.get(l,0),h)
                    for modulus in (16,24,32,48,64):
                        if l%modulus==0:
                            # A putative zero needs linear/modulus + quadratic
                            # to vanish modulo gcd(modulus, gradient gcd).
                            assert (linear//modulus+quadratic)%math.gcd(h,modulus)
                    if abs(linear)==64:
                        assert quadratic%2==0 and all_first_derivatives_even(k)
                        boundary['Q=64 first order boundary']+=1
                elif group in ('single_bad','single_good'):
                    assert r==7 and linear==0
                    assert abs(quadratic)==(8 if group=='single_bad' else 0)
                else: assert r==6 and linear==quadratic==0
                if group in ('single_good','zero'):
                    assert quartic_witness([x+16*y for x,y in zip(coreD,Tcore)],256); q16+=1
                counts[group]+=1; pairs[(r,abs(linear), abs(quadratic) if not linear else None)]+=1
    n=len(labels); assert counts=={g:n*8*k for g,k in g0.items()}
    print('distinct energy-64 labeled residuals:', len(seen))
    for k,v in sorted(pairs.items()): print('  (Koszul rank at D, |linear|, |quadratic| if linear=0)',k,':',v)
    print('universal rank-five classes:',counts['single_bad']+counts['two'])
    print('rank-four classes:',counts['single_good']+counts['zero'])
    print('boundary tests:',dict(boundary),'; modular rank-one slice checks:',upper_tests)
    print('physical gcds by |linear|: quadratic',sorted(g2.items()),'; gradient',sorted(gg.items()))
    print('Q=16 generic-rank-four lower bound: nonzero quartic mod 256 in',q16,'cores')
    print('This enumerates the parametrization, not all corrections or all budget-64 integral tensors.')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--quick',action='store_true');main(ap.parse_args().quick)
