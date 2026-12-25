from collections import defaultdict,Counter
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import json,sys
B=Path(sys.argv[1]); evidence=Path(__file__).resolve().parent; S=10**9; R=47
logs=[json.loads(l) for l in (evidence/'universal-H3-R47.log').read_text().splitlines()]
def read(name): return json.load(open(B/name))
def roots(maxr): return sum(2*isqrt(R*r2)+1 for r1 in range(33,maxr+1) for r2 in range(22,r1+1))
def ceil(a,b):return -(-a//b)
assert roots(69)==93144
def one(row):
    r, s, t=[ceil(int(row[i][0])*R,S) for i in (0,1,3)]
    for i,v in [(0,r),(1,s),(3,t)]:
        lo,hi=map(int,row[i]); assert lo*R<=v*S<=hi*R and hi-lo<=1
    assert 33<=r<=69 and 22<=s<=r and t*t<=R*s
    a,b=map(int,row[2]);assert 0<=a<b<=3*S//10
    return (r,s,t),a,b
def intervals(rows):
    d=defaultdict(list)
    for row in rows:
        k,a,b=one(row);d[k].append((a,b))
    for k,ll in d.items():
        ll.sort()
        assert all(p[1]<=q[0] for p,q in zip(ll,ll[1:]))
    return d
prev=None
for i,prefix in enumerate(('run','glue','split')):
    rows=read(f'U47-stage{i+1}.json'); log=logs[i]; assert log['pending']==len(rows)
    m=log['roots'];p=log['splits'];v=log['visits'];l=log['leaves']
    assert v==m+2*p and l+len(rows)==m+p and l==sum(log['hist'])
    d=intervals(rows)
    if prev is not None:
        assert m==sum(map(len,prev.values()))
        for key,ll in d.items():
            for a,b in ll: assert any(c<=a<b<=e for c,e in prev[key])
    else: assert m==roots(69)
    print(prefix,'roots',m,'nodes',v,'split',p,'closed',l,'pending',len(rows),'triples',len(d))
    prev=d
assert not prev
# Norm and domain constants; dyadic root exponent upper uses 4+sqrt(47)<16.
assert 47<12**2 and F(7,10)>F(1,16)
# Dimension theorem exact arithmetic bounds (ln2 > .6931)
beta=F(118200,10**6);w=F(11270,10**6);ln2=F(6931,10000)
assert F(16)-8*beta/ln2>F(14635,1000)
assert 47*beta< (8+2*w)*ln2
assert 63*beta< (12+2*w)*ln2
assert sum(w*d for w,d in zip([11270,151491,11445,21121,1014],[1,1,2,3,5]))<260000
for label in ['cover','direct']:
    words=(evidence/f'dense-angular-{label}.log').read_text().split(' levels ')
    data=words[0].split()
    n,l=int(data[1]),int(data[3])
    levels=__import__('ast').literal_eval(words[1])
    assert sum(levels.values())==l and n==(4*l-1)//3 and max(levels)<32
    assert sum(F(v,4**k) for k,v in levels.items())==1
    print('shifted',label,n,l,'complete Kraft sum and quadtree')
print('PASS exact frontier nesting, integer rank/trace metadata, conservation, angular constants')
