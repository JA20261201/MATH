from itertools import combinations_with_replacement,product
from math import comb
def run(n):
    edges=[(a,b) for a in range(n) for b in range(a,n)]
    graphs=choices=0
    for es in combinations_with_replacement(edges,n-1):
        graphs+=1
        for rev in product([0,1], repeat=sum(a!=b for a,b in es)):
            choices+=1; itr=iter(rev)
            E=[(b,a) if (a!=b and next(itr)) else (a,b) for a,b in es]
            S=set(range(n)); sources=[]
            while S:
                comp={min(S)}
                for _ in range(n):
                    comp |= {y for a,b in E if a in comp or b in comp for y in (a,b)}
                S-=comp; sub=[(a,b) for a,b in E if a in comp]
                if len(sub)==len(comp)-1:
                    sources.extend((a,sum(y==a for y,z in sub)) for a in comp if all(z!=a for y,z in sub))
            assert sources and (min(d for _,d in sources)<n-1 or any(all(a==v for a,b in E) for v,_ in sources))
    print(n,graphs,choices)
for n in (3,4,5): run(n)
