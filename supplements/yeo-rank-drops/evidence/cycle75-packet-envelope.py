"""Exhaustive small partition/order check; proof is in Shared-Horizon-Smith-Packets.md."""
import itertools
import math

budgets = partitions = groups = 0
for L in range(1, 8):
    for t in range(5):
        ws = list(itertools.combinations_with_replacement(range(L+1), t))
        partitions += len(ws)
        for b in range(1, L+1):
            profiles = [(sum(x), sum(min(b, h) for h in x),
                         tuple(sum(min(s,h) for h in x) for s in range(b,L+1))) for x in ws]
            for M in range(t*L+2):
                for A in range(t*b+2):
                    S=min(A,M,t*b)
                    p,r=divmod(S,b); ms=min(M,p*L+r)
                    predicted=tuple(min(ms,p*s+r) for s in range(b,L+1))
                    actual={z for size,low,z in profiles if size<=M and low<=A}
                    assert predicted in actual and all(all(x<=y for x,y in zip(z,predicted)) for z in actual)
                    budgets += 1
for L in range(1,5):
    for t in range(1,4):
        full=2**L
        for w in itertools.combinations_with_replacement(range(L+1),t):
            K=list(itertools.product(*(range(0,full,2**k) for k in w)))
            for j in range(L+1):
                image=len({tuple((x*2**j)%full for x in v) for v in K})
                assert math.prod(2**(L-j) for _ in w)//image==2**sum(min(L-j,k) for k in w)
                groups+=1
print(f'PASS: {budgets} two-budget sets, {partitions} base partitions, {groups} direct subgroup-image comparisons.')

ceiling_cases=0
for L in range(1,6):
    for t in range(4):
        ps=list(itertools.combinations_with_replacement(range(L+1),t))
        for u in ps:
            us=tuple(reversed(u))
            ws=[w for w in ps if all(x<=y for x,y in zip(w,u))]
            for b in range(1,L+1):
                all_profiles=[(sum(w),sum(min(b,h) for h in w),
                      tuple(sum(min(s,h) for h in w) for s in range(b,L+1))) for w in ws]
                for M in range(sum(u)+2):
                    for A in range(sum(min(b,h) for h in u)+2):
                        a=min(A,M,sum(min(b,h) for h in u))
                        p=min(sum(h>=b for h in u),a//b)
                        exact=tuple(min(M,a+sum(min(s,h)-b for h in us[:p])) for s in range(b,L+1))
                        feasible={z for n,f,z in all_profiles if n<=M and f<=A}
                        assert exact in feasible and all(all(x<=y for x,y in zip(z,exact)) for z in feasible)
                        ceiling_cases+=1
print(f'PASS: {ceiling_cases} variable-ceiling budget instances checked by exhaustive partition enumeration.')
