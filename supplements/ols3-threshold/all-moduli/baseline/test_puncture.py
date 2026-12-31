from itertools import combinations, permutations,product
from collections import Counter
grid=list(product(range(3),repeat=4))
atoms = [(i,j,(i+j)%3,(i+2*j)%3) for i,j in product(range(3),repeat=2)]
# Translate the removed atom to (0,0,0,0): removed row and column at index zero.
def labels(pair):
    indices={tuple(a[i] for i in pair):n for n,a in enumerate(atoms)}
    return [indices[tuple(x[i] for i in pair)] for x in grid]
cuts=[]
for j in [1,2,3]:
    cuts.append(list(zip(labels((0,j)),labels(tuple(k for k in range(4) if k not in (0,j))))))
slots=[i for i in range(81) if all(a and b for cut in cuts for a,b in [cut[i]])]
assert len(slots)==48
edges = {cuts[0][i]:i for i in slots}
def ok(S,cut):
    rows=[0]*9
    for i in S:
        r,c=cut[i]; rows[r]|=1<<c
    base={}
    for x in rows:
        while x:
            bit=x&-x
            if bit not in base: base[bit]=x; break
            x^=base[bit]
    if len(base)!=4:return False
    for x in rows:
        sq=0
        while x:
            k=x&-x;x-=k;sq^=rows[k.bit_length()-1]
        if sq: return False
    return True
candidates=set()
U=set(range(1,9))
for row in combinations(sorted(U),4):
    for col in permutations(sorted(U-set(row))):
        matching=tuple(edges.get(rc,-1) for rc in zip(row,col))
        if -1 in matching: continue
        a=frozenset(matching)
        candidates.add(a)
        for p in slots:
            candidates.add(a|{p})
print('first-cut seeded',Counter(map(len,candidates)))
for ix,cut in enumerate(cuts):
    candidates={S for S in candidates if ok(S,cut)}
    print('cut',ix+1,Counter(map(len,candidates)))
print('some',sorted(map(sorted,candidates))[:10])
