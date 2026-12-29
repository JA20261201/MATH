#!/usr/bin/env python3
"""Exact standard-library certificate for the ternary negative OA swap; no random trials."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product, permutations

idx = range(3)
triples = list(product(idx, repeat=3))
quadruples = list(product(idx, repeat=4))
def target(sign):
    result = {q: 0 for q in quadruples}
    for x,y in product(idx, repeat=2):
        z,d = (2*x-y)%3, (x-y)%3
        if d == 2:
            result[x,y,z,d] = 2
        else:
            result[x,y,z,d] = 1
            result[x,y,z,1-d] = sign
    return result

def delta(i,j,k):
    return int(i == j == k)

def alternating(i,j,k):
    if len({i,j,k})<3:
        return 0
    return (-1)**sum(a>b for a,b in combinations((i,j,k),2))

one=(1,1,1)
U,V,W=(1,1,0),(0,1,1),(1,0,1)
w=(1,-1,0)
cw=(-1,1,2)
basis=tuple(tuple(int(i==j) for i in idx) for j in idx)
seven=[(1,w,one,one,one),(-1,w,U,V,W),(-1,w,V,W,U),(-1,w,W,U,V)]
seven += [(1,cw,b,b,b) for b in basis]
X=target(-1)
for x,y,z,d in quadruples:
    i,j,k=x,(y+2)%3,(z+1)%3
    v=sum(a*A[d]*B[i]*C[j]*D[k] for a,A,B,C,D in seven)
    assert v==X[x,y,z,d]==-w[d]*alternating(i,j,k)+2*int(d==2)*delta(i,j,k)
print("7 ordinary integral rank-one terms: all 81 entries match")

# Read the cut blocks from the literal four-tensor before constructing any graph.
rows=list(product(idx,repeat=2))
pair_positions=[(0,1),(0,2),(1,2)]
def trace_cuts(X, sigma, want_edges=False):
    all_edges = set()
    for ij in pair_positions:
        kl=tuple(i for i in range(4) if i not in ij)
        h=(set(range(3))-set(ij)).pop()
        cols = {}
        for col in rows:
            colvals = []
            for row in rows:
                key=[None]*4
                for p,v in zip(ij+kl,row+col): key[p]=v
                colvals.append(X[tuple(key)])
            cols[col]=colvals
        groups=defaultdict(list)
        for col,vals in cols.items():
            supp=tuple(r for r,a in enumerate(vals) if a)
            groups[supp].append(col)
        assert len(groups)==6
        assert Counter((len(s),len(cs)) for s,cs in groups.items())=={(1,1):3,(2,2):3}
        assert sorted(r for s in groups for r in s)==list(range(9))
        for s,cs in groups.items():
            if len(s)==1:
                assert cols[cs[0]][s[0]]==2
                continue
            a,b=s; ca,cb=cs
            x,y=cols[ca],cols[cb]
            assert x[a]*y[b] == x[b]*y[a]
            assert x[a]*x[b] == sigma and abs(x[a])==abs(x[b])==1
            if want_edges:
                for v in idx:
                    def make(row):
                        t=[None]*3; t[h]=v
                        for p,j in zip(ij,rows[row]): t[p]=j
                        return tuple(t)
                    edge=tuple(sorted((make(a),make(b))))
                    assert edge not in all_edges
                    all_edges.add(edge)
    return sorted(all_edges)
edges=trace_cuts(X,-1,True)
trace_cuts(target(1),1)
assert len(edges)==27
adj={t:set() for t in triples}
for a,b in edges: adj[a].add(b); adj[b].add(a)
components=[]
seen=set()
for root in triples:
    if root in seen: continue
    queue=[root]; seen.add(root); tree=[]
    for u in queue:
        for v in sorted(adj[u]):
            if v not in seen:
                seen.add(v); queue.append(v); tree.append(tuple(sorted((u,v))))
    components.append((queue,tree))
assert Counter(len(c) for c,_ in components)=={6:1,3:6,1:3}
def names(vertices):
    return sorted("".join(map(str,x)) for x in vertices)
groups=[set(names(c)) for c,_ in components]
for words in ("000 111 222 102 021 210","001 202 211","002 011 212",
              "010 022 112","020 110 122","100 220 121","101 200 221",
              "012","120","201"):
    assert set(words.split()) in groups

selected_edges=[]; selected_cols=[]
for component,tree in components:
    nodes=set(component)
    es=[edge for edge in edges if set(edge)<=nodes]
    if len(component)==6:
        parts=[{(a,a,a) for a in idx},nodes-{(a,a,a) for a in idx}]
        assert len(es)==9 and all(
            adj[z] == parts[1-i] for i in [0,1] for z in parts[i]
        )
        selected_edges += tree; selected_cols+=component[1:]
    elif len(component)==3:
        assert len(es)==3
        selected_edges+=es; selected_cols+=component
    else:
        assert not es
J=[[int(c in e) for c in selected_cols] for e in selected_edges]
def inverse_and_det(A):
    n=len(A); M=[list(map(Fraction,row))+[Fraction(i==j) for j in range(n)]
                 for i,row in enumerate(A)]
    det=1
    for c in range(n):
        r=next(r for r in range(c,n) if M[r][c])
        if r!=c:
            M[c],M[r]=M[r],M[c]; det=-det
        lead=M[c][c]; det*=lead; M[c]=[v/lead for v in M[c]]
        for i in range(n):
            if i!=c and M[i][c]:
                mult=M[i][c]; M[i]=[a-mult*b for a,b in zip(M[i],M[c])]
    return [a[n:] for a in M],det
inv,det=inverse_and_det(J)
assert len(J)==23 and abs(det)==64
assert all((2*v).denominator==1 for row in inv for v in row)
print("balanced cuts 6-6-6 on both signs; 27 edges: K3,3, six triangles, three isolates")
print("selected 23x23 minor |det|=64 and 2*inverse is integral; dim prolongation=4")
print("Universal lower bound for all Q>=3 and all integral lifts uses the written local-ring argument.")
