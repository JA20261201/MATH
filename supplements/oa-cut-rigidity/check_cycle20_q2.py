#!/usr/bin/env python3
"""Exact certificate for the two low-precision signed ternary OA endpoints.

Stdlib only. Reconstruct true pivot annihilators modulo 4 from the literal
four-array; check the affine cycle identities coefficientwise in all 81 lift
entries and the reduced six-bit rank certificate in all 64 cases. This is
not a bounded search over lifts; see the proof of affine dependence.
"""
from itertools import combinations, product

I = range(3)
V = list(product(I, repeat=3))
Q4 = list(product(I, repeat=4))
pairs = list(product(I, repeat=2))
zero = (0,) * 81


def code(w):
    return ''.join(map(str, w))


def tup(s):
    return tuple(map(int, s))


def rank2(rows):
    basis = {}
    for row in rows:
        n = sum(v % 2 << j for j, v in enumerate(row))
        while n:
            j = n.bit_length() - 1
            if j not in basis:
                basis[j] = n
                break
            n ^= basis[j]
    return len(basis)


def inv4(a):
    """Gauss-Jordan over Z/4; pivot minors are units."""
    n = len(a)
    b = [[v % 4 for v in row] + [int(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    for j in range(n):
        i = next(i for i in range(j, n) if b[i][j] % 2)
        b[i], b[j] = b[j], b[i]
        u = b[j][j]  # 1 and 3 are self-inverse modulo 4.
        b[j] = [u * v % 4 for v in b[j]]
        for i in range(n):
            if i != j:
                u = b[i][j]
                b[i] = [(x - u * y) % 4 for x, y in zip(b[i], b[j])]
    assert all(b[i][j] == int(i == j) for i in range(n) for j in range(n))
    return [r[n:] for r in b]


def signed(cell):
    x, y, z, w = cell
    if z != (2*x-y) % 3:
        return 0
    d = (x-y) % 3
    if d == 2:
        return 2 * int(w == 2)
    return int(w == d) - int(w == 1-d)


Z = {q: signed(q) for q in Q4}
A = [v for v in V if Z[v+(0,)] == 1]
B = [v for v in V if Z[v+(0,)] == -1]
C = [v for v in V if Z[v+(2,)] == 2]


def matrix(lift):
    """Three actual pair-image equation systems, tensored with unused slot."""
    X = {q: Z[q]+4*b for q,b in zip(Q4,lift)}
    out = []
    for k in I:
        ij = [j for j in I if j != k]

        def row(v):
            return tuple(v[j] for j in ij)

        def ins(r,u):
            v = [None]*3
            v[k] = u
            for i,j in enumerate(ij):
                v[j] = r[i]
            return tuple(v)

        def by_k(words, l):
            return next(t for t in words if t[k] == l)

        U = {r: [X[ins(r,l)+(0,)] for l in I]
                + [X[ins(r,l)+(2,)]//2 for l in I] for r in pairs}
        piv = [row(by_k(words,l)) for words in [A,C] for l in I]
        H = [U[r] for r in piv]
        assert all(v % 2 == int(i == j) for i, rr in enumerate(H)
                   for j,v in enumerate(rr))
        Hinv = inv4(H)
        for l in I:
            p, n = (row(by_k(words,l)) for words in (A,B))
            t = [a+b for a,b in zip(U[p],U[n])]
            corr = [sum(t[i]*Hinv[i][j] for i in range(6)) % 4 for j in range(6)]
            assert all(v%2 == 0 for v in corr)
            cut = {r: int(r == p)+int(r == n) for r in pairs}
            for r,co in zip(piv,corr):
                cut[r] -= co
            assert all(sum(cut[r]*U[r][j] for r in pairs)%4 == 0 for j in range(6))
            for u in I:
                out.append([cut[row(v)]%4 if v[k]==u else 0 for v in V])
    return out


G0 = matrix(zero)
ed = [tuple(v for v,a in zip(V,r) if a) for r in G0]
assert len(ed)==len(set(frozenset(e) for e in ed))==27
assert all(len(e)==2 for e in ed)
adj = {v:set() for v in V}
for r,s in ed:
    adj[r].add(s)
    adj[s].add(r)
cc = {}
parts = {}
for r in V:
    if r in cc:
        continue
    queue = [r]
    cc[r] = code(r)
    for v in queue:
        for u in sorted(adj[v]):
            if u not in cc:
                queue.append(u)
                cc[u] = code(r)
    parts[code(r)] = set(queue)
T = ['001','002','010','020','100','101']
iso = ['012','120','201']
K = ['000','021','102','111','210','222']
assert set(cc.values())=={'000',*T,*iso}
assert parts['000']==set(map(tup,K))
assert all(len(parts[t])==3 for t in T) and all(len(parts[t])==1 for t in iso)
assert rank2(G0)==17
cycles = [[i for i,e in enumerate(ed) if set(e)<=parts[t]] for t in T]
for a,b in product(['111','222'],['102','210']):
    square = set(map(tup,['000',a,'021',b]))
    cycles.append([i for i,e in enumerate(ed) if set(e)<=square])
assert list(map(len,cycles))==[3]*6+[4]*4
labels = sorted(parts)


def cycle_matrix(lift):
    g = matrix(lift)
    c = [[sum(g[i][V.index(v)] for i in cy for v in parts[t]) % 4
          for t in labels] for cy in cycles]
    assert all(v in (0,2) for rr in c for v in rr)
    return [[v//2 for v in rr] for rr in c]


def partial_rows(f):
    """Triangle rows on *all* components; square rows on the three isolates."""
    a,b,c,d,e,g = (f.get(tup(v),0) for v in K)
    s = a^b^c^d^e^g
    other = ['100','020','001','101','010','002']
    tr = [[int(t == u) ^ (s*int(t == v)) for t in labels]
          for u,v in zip(T,other)]
    sq = [[a^b,c^d,a^b^c^d], [a^b^d^e,a^e,b^d],
          [a^b^c^g,b^g,a^c], [a^b,a^b^e^g,e^g]]
    return tr,sq


def check(lift):
    f = {v:lift[Q4.index(v+(2,))] % 2 for v in V}
    tr,sq = partial_rows(f)
    actual = cycle_matrix(lift)
    assert tr==actual[:6]
    assert sq==[[r[labels.index(t)] for t in iso] for r in actual[6:]]


check(zero)
for j in range(81):
    check(tuple(int(i==j) for i in range(81)))
bounds = []
for b in product(range(2),repeat=6):
    tr,sq = partial_rows(dict(zip(map(tup,K),b)))
    bounds.append(rank2(tr)+rank2(sq))
assert min(bounds)==6
print('Q=2: 27 literal mod-4 pivot rows, mod-2 rank 17; affine cycle identities on constant + 81 basis directions; 64/64 six-bit rank bounds >=6. Universal written conclusion: prolongation dimension <=4.')


def translated(v):
    x,y,z = v
    return x,(y+2)%3,(z+1)%3


def fourpoly(v):
    return sum(s*t*(1,s,t)[v[0]]*(1,s,t)[v[1]]*(1,s,t)[v[2]]
               for s,t in product([-1,1],repeat=2))


X1 = {}
S = {}
for v in V:
    i,j,k = translated(v)
    distinct = int(len({i,j,k})==3)
    assert fourpoly((i,j,k))==4*distinct
    S[(i,j,k)] = Z[v+(0,)]%2
    assert S[(i,j,k)]==distinct
    for w in I:
        X1[v+(w,)] = distinct*int(w!=2)
        assert (X1[v+(w,)]-Z[v+(w,)]) % 2 == 0
# Exterior basis pairs indexed by their omitted alphabet letter h in F2.
M = []
for h,k in pairs:
    M.append([sum(S[j,l,k]*int(len({i,j,h})==3) for j in I) % 2 for i,l in pairs])
expected = [[int(i==k and l==h) ^ int(h==k and i==l) for i,l in pairs] for h,k in pairs]
assert M==expected and rank2(M)==8
idx = [i for i,r in enumerate(pairs) if r!=(2,2)]
assert rank2([[M[i][j] for j in idx] for i in idx])==8
print('Q=1: 81 integral congruences; four cubes on all 27 cells; Koszul 9x9 = transpose + trace over F2; deleting (2,2) row/column gives an odd 8x8 minor. Universal written lower bound matches rank-4 witness.')
