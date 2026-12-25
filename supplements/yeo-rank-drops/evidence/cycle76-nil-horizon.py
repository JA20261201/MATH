"""Exhaustive small checks for the raw-horizon partition projection (stdlib only)."""
from itertools import combinations_with_replacement, product, accumulate

def vec(m, top):
    return [tuple(reversed(z)) for z in combinations_with_replacement(range(top+1),m)]

def tail(z,k):
    return sum(max(v-k,0) for v in z)

def split(x,b):
    ans=[]
    for v in x:
        q,r=divmod(v,b)
        ans.extend([q+1]*r+[q]*(b-r))
    return sorted(ans,reverse=True)

def weak(x,y):
    n=max(len(x),len(y))
    return all(p<=q for p,q in zip(accumulate(list(x)+[0]*(n-len(x))),
                                    accumulate(list(y)+[0]*(n-len(y)))))

pairs=boxes=prefixes=0
for b in range(1,5):
    for z in vec(3,5):
        h=split(z,b)
        for c in vec(3,3):
            horizons=all(tail(z,b*k)<=b*tail(c,k) for k in range(6))
            assert horizons==weak(h,sorted(c*b,reverse=True))
            pairs+=1
for r in range(5):
    for U0 in vec(r,3):
        U=tuple(i+1 for i in U0)
        for J in range(r,sum(U)+1):
            rem=J-r
            c=[]
            for u in U:
                e=min(rem,u-1); c.append(1+e); rem-=e
            feasible=[v for v in product(*(range(1,u+1) for u in U))
                      if sum(v)==J and list(v)==sorted(v,reverse=True)]
            assert tuple(c) in feasible
            assert [tail(c,k) for k in range(5)]==[max(tail(v,k) for v in feasible) for k in range(5)]
            boxes+=1
for lengths in vec(4,5):
    for j in range(6):
        J=tail(lengths,j)
        greedy=[min(j,u) for u in lengths]
        if J: greedy[0]+=J
        assert all(tail(greedy,m)==tail(lengths,m) for m in range(j+1))
        assert all(tail(greedy,j+k)==max(J-k,0) for k in range(21))
        prefixes+=1
print(f"PASS partition comparisons={pairs}, capped mass/ceiling profiles={boxes}, prefix completions={prefixes}")
print("Scope: small exhaustive regression of written partition theorems, not integral matrix existence.")
joint=0
# Enumerate all pairs (not merely one witness per horizon) vs. closed two-sided test.
for b in [1,2]:
    L=5; t=2; levels=[k for k in range(L+1) if L-b*k>=b]
    W=vec(t,L)
    for M,A in product(range(7),range(5)):
        weights=[w for w in W if sum(w)<=M and sum(min(b,v) for v in w)<=A]
        Astar=min(A,M,t*b); p,rem=divmod(Astar,b); Mstar=min(M,p*L+rem)
        lhs=[t*(L-b*k)-min(Mstar,p*(L-b*k)+rem) for k in levels]
        for U in [(4,), (3,2),(3,1)]:
            r=len(U)
            for J in range(r,sum(U)+1):
                C=[c for c in vec(r,max(U)) if sum(c)==J and all(1<=v<=u for v,u in zip(c,U))]
                cap=[]; jrem=J-r
                for u in U:
                    e=min(u-1,jrem); cap.append(e+1); jrem-=e
                closed=all(d<=b*tail(cap,k) for d,k in zip(lhs,levels))
                brute=any(all(sum(max(L-b*k-v,0) for v in w)<=b*tail(c,k) for k in levels)
                          for w,c in product(weights,C))
                assert closed==brute
                joint+=1
print(f'PASS simultaneous packet/Jordan tests={joint}, direct existential enumeration vs closed criterion')
