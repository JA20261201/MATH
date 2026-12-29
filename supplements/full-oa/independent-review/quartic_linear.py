#!/usr/bin/env python3
"""Third independent test: form actual ideal multiples and do Gaussian
elimination over F3 for each relabeling/BC-swap orbit. Stdlib, Python 3.
Rows have exactly two +1 entries; by the sign-component lemma their ranks
are the same in every odd characteristic and characteristic zero."""
from itertools import combinations,combinations_with_replacement,permutations,product
from collections import Counter
from math import comb
def rank3(rows):
    piv={}
    for i,j in rows:
        v={i:1,j:1}
        while v:
            k=min(v);t=v[k]
            if k not in piv:
                piv[k]={h:(a*t)%3 for h,a in v.items()};break
            for h,a in piv[k].items():
                u=(v.get(h,0)-t*a)%3
                if u:v[h]=u
                else:v.pop(h,None)
    return len(piv)

def verify(n):
    letters=set(range(n)); edges=list(combinations(letters,2)); w=len(edges); U=1<<w
    ie={e:i for i,e in enumerate(edges)}
    perms=[]
    for p in permutations(range(n)):
        image=[ie[tuple(sorted((p[i],p[j])))] for i,j in edges]
        perms.append([sum(1<<image[i] for i in range(w) if m>>i&1) for m in range(U)])
    def norm(a,b,c):return tuple(sorted(a))+(b,c)
    basis=[norm(a,b,c) for a in combinations_with_replacement(range(n),2) for b,c in product(range(n),repeat=2)
           if set((*a,b,c))==letters]
    idx={x:i for i,x in enumerate(basis)}
    rels={}
    for group,(u,v) in enumerate(((0,1),(0,2),(1,2))):
        for e,(i,j) in enumerate(edges):
            pairforms=[]
            if group<2:
                # AB needs A,C; AC needs A,B. Multiply every generator
                # by every complementary monomial, not by vertex traversal.
                for h,t in product(range(n),repeat=2):
                    if group==0:x,y=norm((h,i),j,t),norm((h,j),i,t)
                    else:x,y=norm((h,i),t,j),norm((h,j),t,i)
                    if x in idx: pairforms.append((idx[x],idx[y]))
            else:
                for A in combinations_with_replacement(range(n),2):
                    x,y=norm(A,i,j),norm(A,j,i)
                    if x in idx: pairforms.append((idx[x],idx[y]))
            rels[group,e]=pairforms
    sets={m:{frozenset(e) for i,e in enumerate(edges) if m>>i&1} for m in range(U)}
    def count(x,y):return sum(e!=f and e|f==letters for e,f in product(x,y))
    def cap(a,b,c):
        if n==1:return 1
        if n==2:return 3*(len(a)+len(b)+len(c))+len(a&b)
        star=0 if n<4 else sum(all(frozenset((i,j)) in a&b for j in letters-{i}) for i in letters)
        return (count(a,a)+count(b,b))//2+2*count(a,b)+count(a,c)+count(b,c)+star
    seen=bytearray(U**3);hist=Counter();norbit=0
    for M in range(U**3):
        if seen[M]:continue
        mask=(M%U,(M//U)%U,M//(U**2));a,b,c=mask
        orbit=set()
        for p in perms:
            A,B,C=p[a],p[b],p[c];orbit.update((A+B*U+C*U*U,B+A*U+C*U*U))
        assert not any(seen[t] for t in orbit)
        for t in orbit:seen[t]=1
        norbit+=1
        dim=len(basis)-rank3(row for (k,j),rr in rels.items() if not (mask[k]>>j&1) for row in rr)
        assert dim<=cap(*(sets[m] for m in mask)),(n,mask,dim)
        hist[dim]+=len(orbit)
    assert sum(hist.values())==sum(seen)==U**3
    print('labels',n,'monomials',len(basis),'orbits',norbit,'masks',U**3,'Hilbert-dimension distribution',sorted(hist.items()))
    return U**3
if __name__=='__main__':
    assert __debug__, 'assertions are required'
    assert sum(verify(n) for n in range(1,5))==262665
    def bound(q,k):return 7*k+5*k*k+max(0,comb(k,3)-3*k)
    print('repeated-slot inclusive all-three envelope')
    for q in [3,9,27,81,243,729]:
        s=q*(q-1)//2;k=0
        while bound(q,k)<s:k+=1
        print('q',q,'s',s,'k>=',k,'four-way >=',q*(q+1)//2+k)
    assert bound(81,20)==3220<3240
    print('PASS')
