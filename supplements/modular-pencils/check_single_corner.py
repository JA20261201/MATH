#!/usr/bin/env python3
"""Small diagnostics for Primitive-Single-Corner.md. Pure stdlib, no network.
Actual lifted 9×6 cut matrices -> saturated local equations -> image of their
mod-p^nu kernel in F_p. Finite tests are not proof over all integral lifts."""
from itertools import product
from random import Random
from collections import Counter
from math import prod

L = tuple(range(3))
WORDS = tuple(product(L, repeat=3))
IX = {w:i for i,w in enumerate(WORDS)}
D = lambda i: (i,i,i)
E = lambda i: (i,(i+1)%3,(i+2)%3)
O = lambda i: (i,(i+2)%3,(i+1)%3)

def pencil(d,b,c):
    x = [[0]*27 for _ in range(2)]
    for i in L:
        x[0][IX[D(i)]] = d[i]
        x[1][IX[E(i)]] = b[i]
        x[1][IX[O(i)]] = c[i]
    return x

def inserted(pair,k,l):
    w=list(pair); w.insert(k,l); return tuple(w)

def flat(x,k):
    return [[x[o][IX[inserted(uv,k,l)]] for o in range(2) for l in L]
            for uv in product(L,repeat=2)]

def indrows(m,p):
    b=[[v%p for v in r] for r in m]
    ids=list(range(len(b))); n=len(b[0]); h=0
    for j in range(n):
        z=next((i for i in range(h,len(b)) if b[i][j]),None)
        if z is None: continue
        b[z],b[h]=b[h],b[z]; ids[z],ids[h]=ids[h],ids[z]
        rr=[v*pow(b[h][j],-1,p)%p for v in b[h]]
        for i in range(h+1,len(b)):
            k=b[i][j]; b[i]=[(a-k*bb)%p for a,bb in zip(b[i],rr)]
        h+=1
    return ids[:h]

def invert(m,p,q):
    n=len(m)
    a=[[v%q for v in r]+[int(i==j) for j in range(n)] for i,r in enumerate(m)]
    for j in range(n):
        z=next(i for i in range(j,n) if a[i][j]%p)
        a[j],a[z]=a[z],a[j]
        t=pow(a[j][j],-1,q); a[j]=[v*t%q for v in a[j]]
        for i in range(n):
            if i!=j:
                d=a[i][j]; a[i]=[(v-d*w)%q for v,w in zip(a[i],a[j])]
    return [r[n:] for r in a]

def exact_graph(x,p,q):
    # Normalize each whole weak column by its actual p-content. In skew fixtures
    # exactly one of the 18 original columns can be weak. No reductions first.
    rows=[]; levels=[]; pairs=list(product(L,repeat=2))
    for k in L:
        m=flat(x,k)
        for j in range(6):
            if all(r[j]%q==0 for r in m):
                raise ValueError("zero residue column; skew test has none")
            e=0
            while all(r[j]%p==0 for r in m):
                for r in m: r[j]//=p
                e+=1
            if e: levels.append(e)
        piv=indrows(m,p); assert len(piv)==6
        inv=invert([m[i] for i in piv],p,q)
        for i in range(9):
            if i in piv: continue
            coeff=[sum(m[i][j]*inv[j][h] for j in range(6))%q for h in range(6)]
            for l in L:
                row=[0]*27; row[IX[inserted(pairs[i],k,l)]]=1
                for pos,c in zip(piv,coeff): row[IX[inserted(pairs[pos],k,l)]]=-c
                rows.append(row)
    assert len(rows)==27 and len(levels)==1
    return rows,levels[0]

def reduction_dimension(m,p,q):
    # Minimal-valuation pivot step over Z/q; each nonzero elementary divisor
    # kills that coordinate in the image of ker(Z/q) -> F_p.
    a=[[v%q for v in r] for r in m]; n=len(a[0]); r=0
    powp={0:q}
    for i in range(1,q):
        k=1
        while i%(k*p)==0:k*=p
        powp[i]=k
    while r<len(a) and r<n:
        val,i,j=min((powp[a[i][j]],i,j) for i in range(r,len(a)) for j in range(r,n))
        if val==q:break
        a[r],a[i]=a[i],a[r]
        for row in a:row[r],row[j]=row[j],row[r]
        inv=pow(a[r][r]//val,-1,q)
        rr=[v*inv%q for v in a[r]]
        assert rr[r]==val
        for i in range(r+1,len(a)):
            assert a[i][r]%val==0
            h=a[i][r]//val
            if h:a[i]=[(v-h*w)%q for v,w in zip(a[i],rr)]
            assert not a[i][r]
        # Remaining entries in pivot row can be cleared by column operations
        # since each is divisible by val; lower-right submatrix is unchanged.
        r+=1
    return n-r

def balanced_upper(d,b,c,q):
    # All inverse calls below are on units (only entries 1,2).
    r1=b[1]*pow(c[1],-1,q)%q; r2=b[2]*pow(c[2],-1,q)%q
    v=[1,pow(r2,-1,q),r1]
    u=[b[i]*pow(v[(i+1)%3],-1,q)%q for i in L]
    a=[u[i]*v[i] for i in L]; got=[[0]*27 for _ in range(2)]
    for n,(i,j,k) in enumerate(WORDS):
        hj=u[i]*v[j] if (i+j+k)%3==0 else 0
        got[0][n]=d[i] if i==j==k else 0
        got[1][n]=hj-(a[i] if i==j==k else 0)
    want=pencil(d,b,c)
    assert all((x-y)%q==0 for rr,ss in zip(got,want) for x,y in zip(rr,ss))
    return got

def relabel(x,k,a,sw):
    def change(w):
        w=(*w[k:],*w[:k])
        if sw:w=(w[0],w[2],w[1])
        return tuple((i+a)%3 for i in w)
    ret=[[0]*27 for _ in range(2)]
    for o in range(2):
        for w in WORDS:ret[o][IX[change(w)]]=x[o][IX[w]]
    return ret

def triangle_edges():
    g={}
    for i,j in product(L,repeat=2):
        e,o=E(i),O(j); pos=next(s for s in L if e[s]==o[s])
        for u in L:
            z=tuple(u if s==pos else e[s] for s in L)
            w=tuple(u if s==pos else o[s] for s in L)
            if len(set(z))!=2:continue
            pair=(''.join(map(str,z)), ''.join(map(str,w)), i,j,
                  "h" if pos==0 and i!=0 and u!=0 else "q")
            g.setdefault(''.join(map(str,sorted(z))),set()).add(pair)
    # Edge P,N means b_i z_N = c_j z_P. These are the claimed six rows.
    exp={
      "001":{("010","100",0,1,"q"),("100","001",1,0,"q"),("001","010",2,2,"q")},
      "002":{("002","200",0,2,"q"),("200","020",2,0,"q"),("020","002",1,1,"q")},
      "011":{("011","101",0,1,"q"),("110","011",1,0,"q"),("101","110",2,2,"h")},
      "022":{("022","220",0,2,"q"),("202","022",2,0,"q"),("220","202",1,1,"h")},
      "112":{("112","121",0,0,"q"),("121","211",1,2,"q"),("211","112",2,1,"q")},
      "122":{("212","221",0,0,"q"),("122","212",1,2,"q"),("221","122",2,1,"q")}}
    assert g==exp

def check():
    triangle_edges(); rng=Random(2138009); count=Counter(); dims=Counter()
    for p,nu in [(2,1),(3,1),(5,1),(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]:
        q=p**nu; units=[x for x in range(1,q) if x%p]
        for f0,g0 in product(range(0,q,p),repeat=2):
            b=[f0,rng.choice(units),rng.choice(units)]
            c=[g0,rng.choice(units),rng.choice(units)]
            d=[rng.choice(units) for _ in L]
            k=rng.randrange(3); a=rng.randrange(3); sw=rng.randrange(2)
            bas=pencil(d,b,c)
            if (prod(b)-prod(c))%q==0:
                got=relabel(balanced_upper(d,b,c,q),k,a,sw)
                assert sum(len(indrows(flat(got,j),p))==6 for j in L)>=2
                count["balanced"]+=1
            else:
                bas=relabel(bas,k,a,sw)
                for tag,x in [('literal',bas),
                              ('perturbed',[[v+q*rng.randint(-3,3) for v in sr] for sr in bas])]:
                    g,t=exact_graph(x,p,q); h=reduction_dimension(g,p,q)
                    assert 1<=t<nu and h<=4,(p,nu,d,b,c,k,a,sw,tag,h)
                    if tag=='literal':assert h==4
                    dims[tag,h]+=1
                count["unbalanced"]+=1
    # Check the literal deepest-digit example and that a neighboring weak
    # graph equation really can lose precision in a single cut image.
    x=pencil((1,1,1),(2,1,1),(6,1,1)); x[1][IX[(0,2,0)]]+=8
    m=flat(x,0); c=[r[3]//2 for r in m]
    assert (c[2*3+0]-c[0*3+2])%8==4
    g,t=exact_graph(x,2,8); assert t==1 and reduction_dimension(g,2,8)<=4
    print("all 18 triangle edges and their precisions verified")
    print("local fixtures:",dict(count),"reduction dimensions:",dict(dims))
    print("Q=8: a genuine weak-neighbor residual is 4 mod 8; all-lifts bound passes")
    print("finite diagnostics, not a proof over all possible lifts")
if __name__=='__main__':check()
