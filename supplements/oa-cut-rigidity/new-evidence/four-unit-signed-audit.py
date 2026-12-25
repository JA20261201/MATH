"""Finite support/valuation replay for the new four-energy theorem. Standard library only."""
from collections import Counter
from itertools import combinations,permutations,product
from math import comb,gcd
def permsupp(shape, perm):return tuple(sorted((perm[x],perm[y]) for x,y in shape))
def supports(n):
    v=range(n); pairs=list(product(v,repeat=2)); seen=set(); pp=list(permutations(v))
    for l in range(1,5):
        for s in combinations(pairs,l):
            if s in seen or set(sum(([a,b] for a,b in s),[]))!=set(v):continue
            reached={0}
            for i in v:
                for a,b in s:
                    if a in reached or b in reached:reached.update([a,b])
            if len(reached)<n:continue
            for perm in pp:
                seen.add(permsupp(s,perm))
            if any((a,b) in s and (b,c) in s and (c,d) in s for a,b,c,d in permutations(v,4)):continue
            yield s
def poly(H):
    n=len(H); I=[[int(i==j) for j in range(n)] for i in range(n)]; V=[I]; cs=[1]
    for k in range(1,n+1):
        w=[[sum(H[i][t]*V[-1][t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        a=sum(w[i][i] for i in range(n)); assert a%k==0;c=a//k
        cs.append(c)
        if k<n:V.append([[int(i==j)*c-w[i][j] for j in range(n)] for i in range(n)])
    return cs,V
def ev(co,x):
    out=0
    for c in co:out=x*out+c
    return out
def primes(x):
    out=[];i=2
    while i*i<=x:
        if x%i==0:
            out.append(i)
            while x%i==0:x//=i
        i+=1
    return out+([x] if x>1 else [])
def good(d,q,ps,den):
    for p in ps:
        while den%p==0 and q%p==0:
            den//=p;q//=p
        if den%p!=0 and q%p==0:return True
    return False
cnt=Counter();D=[*range(3,33),62,66,126,130,254,258,510,514,1022,1026,2046,2050];P={d:primes(d) for d in D}
for n in range(1,6):
    for s in supports(n):
        signs=list(product((-1,1),repeat=len(s)))+([(-2,),(2,)] if len(s)==1 else [])
        for eps in signs:
            H=[[0]*n for _ in range(n)]
            for (a,b),e in zip(s,eps):H[a][b]=e
            cs,V=poly(H); adjco=[tuple(B[i][j] for B in V) for i in range(n) for j in range(n)]
            cnt['signed connected supports']+=1
            for d in D:
                det=abs(ev(cs,d));assert det>0
                divisor=det
                for co in adjco:divisor=gcd(divisor,ev(co,d))
                den=det//divisor
                for p in P[d]:
                    dQ=d**3*p
                    assert good(d,dQ,[p],den) or any(good(d,dQ,[r],den) for r in P[d]),(s,eps,d,p,den)
                    cnt['denominator-prime trials']+=1
                    if not good(d,dQ,[p],den):cnt['alternate-prime needed']+=1
for k in range(6,101):
    L=comb(2*k,k)//2
    assert 6*comb(2*k-4,k-2)<L and 6*(k+1)*comb(k-1,(k-1)//2)<L
for k in [4,5]:
    caps=[(2*(k+1)//(2*(k+1)-t))*comb(2*k-t,(2*k-t)//2) for t in range(k+1,2*k+1)]
    if k==4:assert caps==[6,4,3,5] # t=5 gets 3 by complement exclusion
    else:assert caps==[12,6,6,4,6]
print(dict(cnt));print('parameter cap checks: k=4..100 passed')
