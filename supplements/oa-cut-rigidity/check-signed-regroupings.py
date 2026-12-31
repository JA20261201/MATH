"""Verify actual integer grouped slices, not just the offset table.

A finite diagnostic for Signed-Swap-Regrouping.md. No external dependencies.
"""
from collections import defaultdict
from itertools import combinations

def check(p, f, lam):
    m=len(f); q=p**m
    def dig(a): return [(a//p**i)%p for i in range(m)]
    def enc(a): return sum((v%p)*p**i for i,v in enumerate(a))
    def add(a,b): return enc([x+y for x,y in zip(dig(a),dig(b))])
    def neg(a): return enc([-x for x in dig(a)])
    def mul(a,b):
        v=[0]*(2*m-1)
        for i,x in enumerate(dig(a)):
            for k,y in enumerate(dig(b)): v[i+k]+=x*y
        for u in reversed(range(m,len(v))):
            for i,t in enumerate(f): v[u-m+i]-=v[u]*t
        return enc(v[:m])
    def inv(a): return next(b for b in range(1,q) if mul(a,b)==1)
    for a in range(1,q): assert mul(a,inv(a))==1
    il=inv(lam); delta=inv(add(lam,neg(1)))
    S={add(i,mul(j,delta)) for i in range(p) for j in range(p)}
    h=len(S); n=q*q; r=n-h
    def word(a,b): return (a,b,add(a,b),add(a,mul(lam,b)))
    words={word(a,b) for a in range(q) for b in range(q)}
    A={word(z,neg(mul(z,il))) for z in S}
    B={word(add(z,1),neg(mul(z,il))) for z in S}
    active=A|B
    assert len(active)==2*h and all(w[3]==0 for w in A) and all(w[3]==1 for w in B)
    def pair(w,I): return tuple(w[i] for i in I)
    out=[]
    for s in [+1,-1]:
        Z={w:2 for w in words-active}
        for w in active:
            assert w not in Z
            Z[w]=1
            w1=w[:3]+(1-w[3],)
            assert w1 not in words and w1 not in Z
            Z[w1]=s
        assert sum((val-(2 if w in words else 0))**2 for w,val in Z.items())==4*h
        links=[]; rank1s=[]
        for I in combinations(range(4),2):
            J=tuple(t for t in range(4) if t not in I)
            columns=defaultdict(dict)
            for w,val in Z.items(): columns[pair(w,I)][pair(w,J)]=val
            norm=set()
            for d in columns.values():
                l=sorted(d); v=d[l[0]]; assert v and all(a%v==0 for a in d.values())
                norm.add(tuple((k,d[k]//v) for k in l))
            # Distinct normalized nonzero columns of the flattening yield exactly r disjointly supported generators.
            assert len(norm)==r and sum(len(t) for t in norm)==n
            assert len({ij for t in norm for ij,_ in t})==n
            singles={t[0][0] for t in norm if len(t)==1}
            pairs=[t for t in norm if len(t)==2]
            assert len(singles)==n-2*h and len(pairs)==h
            decode={pair(w,J):w for w in words}
            pairs_oriented=[]
            for t in pairs:
                ((a,b),v),((c,d),v1)=t
                assert (v,v1)==(1,s)
                if a!=c and b!=d:
                    cross={(a,d):s,(c,b):1}
                    assert set(cross)<=singles
                    rank1={(a,b):1,(a,d):s,(c,b):1,(c,d):s}
                    assert rank1[(a,b)]*rank1[(c,d)]==rank1[(a,d)]*rank1[(c,b)]
                    assert {k:v for k,v in rank1.items() if k not in cross}==dict(t)
                elif a==c: assert b!=d
                else: assert b==d
                if 3 in I:
                    aa,bb=decode[a,b],decode[c,d]
                    if aa in B: aa,bb=bb,aa
                    assert aa in A and bb in B
                    common=next(i for i in I if i!=3); assert aa[common]==bb[common]
                    pairs_oriented.append((aa,bb))
            if 3 in I:
                # Product over the h oriented relations cancels: both oriented sides cover
                # the same two coordinate multisets in the singleton axes.
                for j in J: assert sorted(w[j] for w,_ in pairs_oriented)==sorted(w[j] for _,w in pairs_oriented)
                links+=pairs_oriented
            rank1s.append(len(norm))
        # Equality of affected triple products propagates through the three explicit matchings.
        edges=defaultdict(set)
        for a,b in links: edges[a].add(b);edges[b].add(a)
        reached=set(); todo=[next(iter(active))]
        while todo:
            u=todo.pop()
            if u not in reached: reached.add(u); todo+=list(edges[u]-reached)
        assert reached==active
        assert (s**h==-1)==(s==-1)
        out.append((s,rank1s))
    print(f'p={p} q={q} slope={lam} h={h} grouped_rank={r} both_signs=6/6 neg_product={(-1)**h} vertices={len(active)}')
    return 12

if __name__=='__main__':
    total=0
    # Each monic modulus x^m + sum(f_i x^i) is explicitly tested to define a field.
    for p,f,lams in [(3,[0],[2]),(5,[0],[2,3,4]),(7,[0],range(2,7)),
                      (3,[1,0],[3,4]),(3,[1,2,0],[3]),(5,[1,1,0],[5])]:
        for lam in lams: total+=check(p,f,lam)
    print(f'{total} exact signed 3-way image-basis checks passed')
