#!/usr/bin/env python3
"""Exact standalone checks for the full signed OA families. Python >=3.10.

The tensor/limit and unbounded-lift arguments are in FullOA.md.
No search, floating-point rank decisions, network, or third-party packages.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product, permutations
from math import comb
from random import Random

PI27 = [0,1,7,3,22,25,21,2,18,9,20,15,26,13,24,11,23,19,8,17,10,6,4,16,14,5,12]

def add(x, y):
    """Little-endian base-three digits, no carries."""
    r, p = 0, 1
    while x or y:
        r += p * ((x % 3 + y % 3) % 3)
        x, y, p = x // 3, y // 3, 3 * p
    return r

def neg(x):
    return add(x, x)

def sub(x, y):
    return add(x, neg(y))

def gap_triple(q, r, p):
    return (r - p + 3*q - 2) // (3*q - 1)

def gap_quartic(q):
    k = 0
    while 7*k + 5*k*k + comb(k, 3) < q*(q-1)//2:
        k += 1
    return k

def stats(q, f):
    h = (q - f) // 2
    n = q*h//3
    r = q*(q-h)
    p = q*f+n
    assert q*h == 3*n and r-p == 2*n
    return h, n, r, p, gap_triple(q,r,p), r+n, 4*q*h

def choices(pi):
    assert len(pi) == len(set(pi)) and all(pi[d] == i for i,d in enumerate(pi))
    fix = [i for i,d in enumerate(pi) if i == d]
    pairs = [(i,d) for i,d in enumerate(pi) if i < d]
    assert all(neg(add(a,b)) in fix for a,b in pairs)
    return fix, pairs

def make_oa(pi, sign=-1):
    q, Z, C = len(pi), Counter(), set()
    for x,y in product(range(q),repeat=2):
        d = sub(x,y)
        w = (x,y,neg(add(x,y)),d)
        C.add(w)
        if pi[d]==d:
            Z[w]=2
        else:
            Z[w]=1
            Z[(*w[:3],pi[d])]=sign
    for i,j in combinations(range(4),2):
        assert len({(w[i],w[j]) for w in C})==q*q
    assert all(w in Z and Z[w] for w in C)
    f,pairs=choices(pi)
    assert sum((v-2*int(w in C))**2 for w,v in Z.items())==4*q*len(pairs)
    return Z

def four_products(pi, positive=False):
    """Expand genuine products directly. The positive case uses omega^2=-1-omega."""
    q=len(pi)
    fixed,pairs=choices(pi)
    value,imag=Counter(),Counter()
    count=0
    def put(abc,dvec,coeff,omega_power=0):
        nonlocal count
        count+=1
        for i,j,k in product(*[range(len(t)) for t in abc]):
            w=(abc[0][i],abc[1][j],abc[2][k])
            re,im=((1,0),(0,1),(-1,-1))[((i+j+k)*omega_power)%3]
            for d,b in dvec.items():
                value[w+(d,)]+=coeff*b*re
                imag[w+(d,)]+=coeff*b*im
    diag={(x,d):Counter({d:2}) for x in range(q) for d in fixed}
    for a,b in pairs:
        m=neg(add(a,b))
        v=sub(a,m)
        phi={a:1,b:1 if positive else -1}
        for x in range(q):
            L=[x,add(x,v),sub(x,v)]
            if x!=min(L):continue
            rows=(L,[sub(i,m) for i in L],[add(i,m) for i in L])
            if positive:
                for j in range(3):
                    put(rows,phi,1,j)
            else:
                put(rows,phi,1)
                for j in range(3):
                    block=[[rows[h][(h+j+u)%3] for u in (0,1)] for h in range(3)]
                    put(block,phi,-1)
            for i in L:
                diag[i,m].subtract(phi)
    for (x,d),c in diag.items():
        put(([x],[sub(x,d)],[add(x,d)]),c,3 if positive else 1)
    target=make_oa(pi,1 if positive else -1)
    assert not any(imag.values())
    assert all(value[w]==(3 if positive else 1)*target[w] for w in value.keys()|target.keys())
    return count

def cut_analysis(Z,q):
    """Read all six oriented cuts from actual entries. Use their disjoint column
    supports for rank, and opposite corners for simple singleton-pair bases."""
    allcuts={}
    for S in combinations(range(4),2):
        U=[i for i in range(4) if i not in S]
        mat={}
        for w,v in Z.items():
            a=tuple(w[i] for i in S)
            b=tuple(w[i] for i in U)
            mat.setdefault(b,{})[a]=v
        assert len(mat)==q*q
        cols=set()
        for col in mat.values():
            assert len(col) in (1,2)
            u=col[min(col)]
            assert all(abs(x)==abs(u) for x in col.values())
            cols.add(tuple((a,b//u) for a,b in sorted(col.items())))
        supports=[a for c in cols for a,v in c]
        assert len(supports)==len(set(supports))==q*q
        single={c[0][0] for c in cols if len(c)==1}
        paired=[]
        for col in cols:
            if len(col)==1:continue
            ((i,j),s),((k,l),t)=col
            assert s==1 and t==-1
            if 3 in S:
                assert i==k and j!=l
            else:
                assert i!=k and j!=l and (i,l) in single and (k,j) in single
                # Replacing this generator by a product only adds two singletons.
                M=Counter({(i,j):1,(k,l):-1,(i,l):-1,(k,j):1})
                assert M[i,j]*M[k,l]==M[i,l]*M[k,j]
                paired.append(((i,j),(k,l)))
        allcuts[S]=(len(cols),paired)
    return allcuts

def components(adj):
    seen={}
    for r in adj:
        if r in seen:continue
        seen[r]=1
        todo=[r]
        bip=True
        for v in todo:
            for w in adj[v]:
                if w not in seen:
                    seen[w]=-seen[v]
                    todo.append(w)
                elif seen[w]==seen[v]:
                    bip=False
        yield bip,todo

def literal_graph(cuts,q,pi):
    adj={v:[] for v in product(range(q),repeat=3)}
    for (i,j),(rank,pairs) in cuts.items():
        if j==3:continue
        k=3-i-j
        for p,n in pairs:
            for u in range(q):
                t=[u]*3
                t[i],t[j]=p
                v=tuple(t)
                t[i],t[j]=n
                w=tuple(t)
                assert v[k]==w[k] and add(v[i],v[j])==add(w[i],w[j])
                adj[v].append(w);adj[w].append(v)
    hist=Counter()
    for bip,c in components(adj):
        sums={add(add(x,y),z) for x,y,z in c}
        assert len(sums)==1
        s=sums.pop()
        hist[(s==0,bip,len(c))]+=1
    p=sum(n for (real,bip,_),n in hist.items() if bip)
    return p,hist

def shifted_graph(pi,s,plus=add,minus=sub):
    q=len(pi)
    adj={}
    for d in range(q):
        neighbors=(pi[d],minus(pi[plus(d,s)],s),plus(pi[minus(d,s)],s))
        adj[d]=[v for v in neighbors if v!=d]
    assert all(d in adj[v] for d in adj for v in adj[d])
    return Counter((b,len(c)) for b,c in components(adj))

def small_cases():
    for name,pi in [('reflection-'+str(q),[neg(d) for d in range(q)]) for q in (3,9,27)]+[('eleven-pairs',PI27)]:
        q=len(pi)
        f=len(choices(pi)[0])
        h,n,r,p,gap,upper,energy=stats(q,f)
        Z=make_oa(pi)
        cuts=cut_analysis(Z,q)
        assert all(size==r for size,edges in cuts.values()) and len(cuts)==6
        val,hist=literal_graph(cuts,q,pi)
        assert hist[True,True,1]==q*f and hist[True,True,6]==n
        if name.startswith('reflection'):
            assert val==q+comb(q,3)
        else:
            assert val==p==234
            quotient=Counter()
            for s in range(1,q):
                hist_s=shifted_graph(pi,s)
                assert all(not bip for bip,t in hist_s)
                quotient.update(hist_s)
            print('27 quotient nonbipartite component sizes',sorted((t,c)for (b,t),c in quotient.items()))
        assert four_products(pi)==upper
        assert four_products(pi,True)==r
        print(name,'OA words',q*q,'nonzeros',len(Z),'energy',energy,'six ranks',r,
              'P111',val,'mod2 before divisions',sum(hist.values()),
              'negative CP terms',upper,'positive CP terms',r)
    print('reflection q r k_min r+k_min CP_upper')
    for m in range(1,10):
        q=3**m
        k=gap_quartic(q)
        r=q*(q+1)//2
        print(q,r,k,r+k,r+q*(q-1)//6)

def polynomial_checks():
    """Explicit F2 linear algebra in the commutative cubic quotient.
    Terms are sorted strings of labels. The g's here need not come from a lift.
    The universal result (including arbitrary g) is algebraic, not enumeration."""
    rng=Random(8746506)
    for q in (3,4,5):
        D=8
        words=lambda n:list(combinations_with_replacement(range(q),n))
        index={w:1<<i for i,w in enumerate(words(D))}
        pairs=list(combinations(range(q),2))
        def reduce_matrix(G):
            equations=set()
            def h(i,j,k):
                i,j=sorted((i,j))
                return [(i,j,k)]+[(v,v,k) for v in range(q) if G[i,j]>>v&1]
            for i,j in pairs:
                for k in (i,j):
                    equations.add(tuple(sorted(h(i,j,k))))
            for i,j,k in permutations(range(q),3):
                # Common cubic term cancels in the difference.
                equations.add(tuple(sorted(h(i,j,k)[1:]+h(i,k,j)[1:])))
            pivots={}
            for ctx in words(D-3):
                for row in equations:
                    z=0
                    for m in row:
                        z^=index[tuple(sorted(m+ctx))]
                    while z:
                        col=z.bit_length()-1
                        if col not in pivots:
                            pivots[col]=z
                            break
                        z^=pivots[col]
            n=len(index)-len(pivots)
            for i in range(q):
                z=index[(i,)*D]
                while z:
                    j=z.bit_length()-1
                    if j not in pivots:
                        pivots[j]=z
                        break
                    z^=pivots[j]
            assert len(pivots)==len(index) and n<=q
            return n
        def tensor_g(mask):
            G={e:0 for e in pairs}
            for i,tr in enumerate(combinations(range(q),3)):
                if mask>>i&1:
                    for v in tr:G[tuple(t for t in tr if t!=v)]|=1<<v
            return G
        cases=[tensor_g(b) for b in range(1<<comb(q,3))] if q<=4 else [tensor_g(0),tensor_g(1023)]
        cases += [{e:rng.randrange(1<<q) for e in pairs} for _ in range(8)]
        dims=Counter(reduce_matrix(G) for G in cases)
        print('binary cubic quotient q,D,cases,dimension histogram',q,D,len(cases),sorted(dims.items()))

def local_counter(s):
    """Build the signed-relation graphs with commuting A copies.
    Each bit of mask is an unordered letter pair opened up in AB, AC or BC."""
    edges=list(combinations(range(s),2))
    n=len(edges)
    data=[]
    for letters in combinations_with_replacement(range(s),4):
        if len(set(letters))!=s:continue
        vertices=sorted({p for p in permutations(letters) if p[0]<=p[1]})
        ed=set()
        for u,p in enumerate(vertices):
            for a,b in ((0,2),(1,2),(0,3),(1,3),(2,3)):
                if p[a]==p[b]:continue
                col=2 if a==2 else b-2
                e=edges.index(tuple(sorted((p[a],p[b]))))
                z=list(p)
                z[a],z[b]=z[b],z[a]
                z[:2]=sorted(z[:2])
                v=vertices.index(tuple(z))
                if u<v:ed.add((u,v,1<<(n*col+e)))
        data.append((len(vertices),sorted(ed)))
    def val(mask):
        tot=0
        for N,E in data:
            adj=[[] for _ in range(N)]
            for i,j,k in E:
                if not mask&k:adj[i].append(j);adj[j].append(i)
            seen=[0]*N
            for i in range(N):
                if seen[i]:continue
                seen[i]=1;st=[i];b=1
                for v in st:
                    for j in adj[v]:
                        if seen[j]==seen[v]:b=0
                        if not seen[j]:
                            st.append(j);seen[j]=-seen[v]
                tot+=b
        return tot
    return edges,val

def quartic_checks():
    total=0
    for s in range(1,5):
        es,val=local_counter(s)
        n=len(es)
        pp=[(1<<i,1<<j) for i,e in enumerate(es) for j,f in enumerate(es)
            if i!=j and len(set(e+f))==s]
        def cross(x,y):
            return sum(bool(i&x and j&y) for i,j in pp)
        stars=[sum(1<<i for i,e in enumerate(es) if v in e) for v in range(s)]
        T=range(1<<n)
        tab=[[cross(x,y) for y in T] for x in T]
        hist=Counter()
        for a,b,c in product(T,repeat=3):
            d=val(a|(b<<n)|(c<<(2*n)))
            if s==1: bound=1
            elif s==2: bound=3*(a+b+c)+a*b
            else:
                bound=(tab[a][a]//2+tab[b][b]//2+2*tab[a][b]+tab[a][c]+tab[b][c])
                if s==4:
                    bound+=sum(1 for star in stars if a&b&star==star)
            assert d<=bound,(s,a,b,c,d,bound)
            hist[d]+=1
        assert sum(hist.values())==1<<(3*n)
        total+=sum(hist.values())
        print('quartic support size',s,'count',sum(hist.values()),'dimensions',sorted(hist.items()))
    assert total==262665
    print('verified every local mask',total)

class K:
    """F_3[w]/(w^m-w-1). The code checks the field by multiplication."""
    def __init__(self,m):
        t=self.t=3**m
        self.plus=[[add(x,y) for y in range(t)] for x in range(t)]
        self.minus=[[sub(x,y) for y in range(t)] for x in range(t)]
        def mul(x,y):
            # Schoolbook convolution, followed by monic reduction.
            a=[x//3**i%3 for i in range(m)]
            b=[y//3**i%3 for i in range(m)]
            z=[0]*(2*m-1)
            for i,u in enumerate(a):
                for j,v in enumerate(b):
                    z[i+j]+=u*v
            for j in reversed(range(m,len(z))):
                z[j-m]+=z[j]
                z[j-m+1]+=z[j]
            return sum(z[i]%3*3**i for i in range(m))
        self.M=[[mul(x,y) for y in range(t)]for x in range(t)]
        assert all(len(set(row))==t for row in self.M[1:])
        self.sq=[self.M[x][x] for x in range(t)]
        self.S=set(self.sq[1:])
        assert len(self.S)==(t-1)//2 and neg(1) not in self.S
    def match(self):
        t=self.t
        a,b=3,sub(1,3)
        assert a in self.S and b not in self.S and b!=0
        assert {self.sq[v] for v in self.S}==self.S
        pi=[None]*(t*t)
        for x in range(t):
            d=x+t*self.sq[x]
            pi[d]=d
            # Match (x,x²+a v²) to (x+v,(x+v)²+b v²).
            for v in self.S:
                y=self.plus[x][v]
                u=x+t*self.plus[self.sq[x]][self.M[a][self.sq[v]]]
                w=y+t*self.plus[self.sq[y]][self.M[b][self.sq[v]]]
                assert pi[u] is None and pi[w] is None and u!=w
                pi[u]=w;pi[w]=u
        assert all(pi[y]==x for x,y in enumerate(pi))
        fixed={i for i,d in enumerate(pi) if i==d}
        assert len(fixed)==t
        for d,y in enumerate(pi):
            x=self.minus[neg(d%t)][y%t]
            h=self.minus[neg(d//t)][y//t]
            assert x+t*h in fixed
        return pi
    def graphs(self,pi):
        t=self.t
        plus=lambda x,y:self.plus[x%t][y%t]+t*self.plus[x//t][y//t]
        minus=lambda x,y:self.minus[x%t][y%t]+t*self.minus[x//t][y//t]
        return [shifted_graph(pi,s,plus,minus) for s in (t,1)]

def parabola_checks():
    for m in (3,5):
        f=K(m)
        q=f.t**2
        g=f.graphs(f.match())
        assert g==[Counter({(False,q):1}),Counter({(False,q-3):1,(False,3):1})]
        print('parabola q',q,'vertical/horizontal nonbipartite sizes',
              [sorted(size for bip,size in c.elements()) for c in g])
        h,n,r,p,gap,upper,energy=stats(q,f.t)
        print('h,N,r,P111,gap,r+gap,CP_upper,energy',h,n,r,p,gap,r+gap,upper,energy)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use normal Python with assertions enabled.')
    small_cases()
    polynomial_checks()
    quartic_checks()
    parabola_checks()
    print('All exact checks passed.')
