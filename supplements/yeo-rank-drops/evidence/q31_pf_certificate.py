# Independent exhaustive row-multiset upper-bound certificate.
# Every cap stored as an integer / 2**32, rounded UP after division.
from collections import Counter
from math import isqrt
import sys
TRACE = "--no-trace" not in sys.argv
D=2**32
types=[]
def sqpart(budget,hi=4,prefix=()):
    if prefix: yield prefix
    for a in range(min(hi,isqrt(budget)),1-1,-1):
        yield from sqpart(budget-a*a,a,prefix+(a,))
for d in range(-3,4):
    for off in sqpart(14-d*d):
        w=d*d+sum(a*a for a in off)-1
        if w>0: types.append((w,d,off))
types.sort()
stats=Counter()
survivors=[]
max_round=0
def check(rows):
    global max_round
    if TRACE and sum(d for _,d,_ in rows)<0:return
    stats['trace_nonnegative']+=1
    if all(sum(off)<4+d for _,d,off in rows):
        stats['initial_row_sum']+=1
        return
    rr = rows+[(0,0,(1,))]*15
    caps=[D]*len(rr)
    for rnd in range(1,4):
        # If a cap is below D, the normalized eigenvector cannot attain its maximum there.
        order=sorted(range(len(rr)), key=caps.__getitem__,reverse=True)
        oo=[caps[i] for i in order]
        pos=[0]*len(rr)
        for k,i in enumerate(order):pos[i]=k
        new=[]
        for i,(_,d,off) in enumerate(rr):
            num=sum(a*oo[k+(k>=pos[i])] for k,a in enumerate(off))
            new.append(min(caps[i],(num+3+d)//(4+d)))
        if max(new)<D:
            stats['excluded']+=1
            max_round=max(max_round,rnd)
            return
        if caps==new:break
        caps=new
    survivors.append(rows)
    stats['survivors']+=1
def gen(start,B,rows):
    stats['all_patterns']+=1
    check(rows)
    for i in range(start,len(types)):
        w,d,off=types[i]
        if w>B: break
        gen(i,B-w,rows+[types[i]])
gen(0,13 if TRACE else 12,[])
print('types',len(types),'stats',stats,'max round',max_round)
for s in survivors:print('SURVIVOR',s)
assert len(types)==174
assert max_round==3
if TRACE:
    assert stats=={'all_patterns':86652,'trace_nonnegative':50197,'excluded':28541,
                   'initial_row_sum':21654,'survivors':2}
    assert survivors==[
        [(1,1,(1,)),(1,1,(1,)),(11,-2,(1,)*8)],
        [(1,1,(1,)),(12,-1,(1,)*12)]
    ]
else:
    assert stats=={'all_patterns':44707,'trace_nonnegative':44707,'excluded':26094,
                   'initial_row_sum':18604,'survivors':9}
    assert survivors==[
        [(1,-1,(1,)),(11,-2,(1,)*8)],
        [(1,0,(1,1))]*2+[(10,-2,(1,)*7)],
        [(1,0,(1,1)),(11,-2,(1,)*8)],
        [(1,1,(1,)),(11,-2,(1,)*8)],
        [(3,-1,(1,)*3)]*4,
        [(11,-2,(1,)*8)],
        [(12,-3,(1,)*4)],
        [(12,-2,(1,)*9)],
        [(12,-1,(1,)*12)]
    ]
