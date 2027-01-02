#!/usr/bin/env python3
"""Prime-field checks of fixed-action compression on actual coefficient modules.

Python 3.8+, standard library. Adapted from the JointCost and DefectModules
controls. Matrices are tuples of sparse columns. A nonzero defect summand plus regular product block is conjugated by
invertible elementary changes of basis before relation recovery. We compare
cup maps by their graphs modulo the predicted denominators, not just ranks.
"""
import argparse
import random
import sys
from math import inf


def check(condition, message):
    if not condition:
        raise ValueError(message)


def add(p, v, a, w):
    """In-place v += a*w."""
    for i, b in w.items():
        c = (v.get(i, 0) + a*b) % p
        if c:
            v[i] = c
        else:
            v.pop(i, None)


def apply(p, A, v):
    out = {}
    for i, a in v.items():
        add(p, out, a, A[i])
    return out


def mul(p, A, B):
    return tuple(apply(p, A, v) for v in B)


def power(p, A, k):
    B = tuple({i: 1} for i in range(len(A)))
    for _ in range(k):
        B = mul(p, A, B)
    return B


def eliminate(p, A, solve=False):
    pivots, null = {}, []
    for j, col in enumerate(A):
        v, w = col.copy(), {j: 1} if solve else {}
        while v:
            i = min(v)
            if i not in pivots:
                a = pow(v[i], -1, p)
                pivots[i] = ({k: b*a % p for k, b in v.items()},
                             {k: b*a % p for k, b in w.items()})
                break
            a = -v[i]
            x, y = pivots[i]
            add(p, v, a, x)
            add(p, w, a, y)
        else:
            if solve:
                null.append(w)
    return tuple(x for x, _ in pivots.values()), tuple(null)


def basis(p, A):
    return eliminate(p, A)[0]


def ker(p, A):
    return eliminate(p, A, True)[1]


def block(v, start, end):
    return {k-start: a for k, a in v.items() if start <= k < end}


def shift(v, n):
    return {i+n: a for i, a in v.items()}


def first(p, A, n):
    return basis(p, (block(v, 0, n) for v in A))


def subset(p, A, B):
    return len(basis(p, A+B)) == len(basis(p, B))


def differential(p, N, X, T, Y, degree):
    # Column block j is in bidegree (degree-j,j). The vertical
    # differential carries the Koszul sign of the horizontal degree.
    n = len(N)
    cols = []
    for j in range(degree+1):
        i = degree-j
        H, K = (X if i % 2 else N), (Y if j % 2 else T)
        for h, k in zip(H, K):
            v = shift(h, n*j)
            add(p, v, (-1)**i, shift(k, n*(j+1)))
            cols.append(v)
    return tuple(cols)


def unit(i):
    return {i: 1}


def target(p, A, B, T):
    # Representatives of the T-fixed part of ker(A)/im(B).
    n = len(A)
    cols = tuple({**a, **shift(t, n)} for a, t in zip(A, T))
    cols += tuple(shift(b, n) for b in B)
    return first(p, ker(p, cols), n)


def equal(p, A, B, name):
    check(subset(p, A, B) and subset(p, B, A), name + ' space mismatch')


def extend(p, A, B):
    # Preserve the input columns, not just their span.
    out = ()
    for v in A+B:
        if not subset(p, (v,), out):
            out += (v,)
    return out


def dual(p, B):
    # Coordinates of each standard vector in the square basis B.
    cols = []
    for i in range(len(B)):
        z, = ker(p, B+(unit(i),))
        a = -pow(z[len(B)], -1, p)
        cols.append({j: a*b % p for j, b in z.items() if j < len(B)})
    return tuple(cols)


def intersect(p, A, B):
    return basis(p, mul(p, A, first(p, ker(p, A+B), len(A))))


def realize(p, r, s, n, R, S, W, Wp, C):
    # The first f coordinates are the given space K. Adapt to both flags.
    f, V = len(n), ker(p, n)
    flags = extend(p, W, intersect(p, Wp, V))
    flags = extend(p, extend(p, extend(p, flags, Wp), V), power(p, n, 0))
    coords = dual(p, flags)
    N, T = list(n), [{} for _ in n]

    def row(length):
        cells = list(range(len(N), len(N)+length))
        N.extend([unit(i) for i in cells[1:]]+[{}])
        T.extend({} for _ in cells)
        return cells

    heads = []
    for i, b in enumerate(flags):
        width = 1 if not apply(p, n, b) else r-1
        m = 1 if i < len(W) else r-1 if i < len(Wp) else r
        cells = row(m)
        heads.append(unit(cells[0]))
        for _ in range(s-2):
            nxt = row(width)
            for j, k in zip(cells, nxt):
                T[j] = unit(k)
            cells = nxt
        for j in cells:
            T[j] = b
            b = apply(p, n, b)
    lift = mul(p, heads, coords)
    for i, edge in enumerate(extend(p, R, S)):
        a, b = block(edge, 0, f), block(edge, f, 2*f)
        v = row(r)
        d = apply(p, T, apply(p, lift, b))
        for j in v:
            T[j] = d
            d = apply(p, N, d)
        u = row(r-1 if i < len(R) else 1)
        N[u[-1]] = a
        for j, k in zip(u, v[-len(u):]):
            T[j] = unit(k)
    for c in C:
        z, = row(1)
        N[z] = c
    return tuple(N), tuple(T)


def profile(p, f, edges, flag, stage, rounds):
    left = tuple(block(v, 0, f) for v in edges)
    right = tuple(block(v, f, 2*f) for v in edges)
    B = basis(p, mul(p, right, ker(p, left)))
    check(subset(p, flag, B), 'flag outside multivalued part')
    check(subset(p, stage, mul(p, left, ker(p, right))), 'invalid seed')
    denominators = []
    for _ in range(rounds):
        denominators.append(basis(p, flag+intersect(p, B, stage)))
        z = first(p, ker(p, right+stage), len(edges))
        nxt = basis(p, mul(p, left, z))
        check(subset(p, stage, nxt), 'preimage filtration')
        stage = nxt
    return B, denominators


def correspondence(p, A, B, T, Y):
    # Graph x -> Yv modulo Y(ker B), with Ax=0, Tx=Bv.
    d = len(A)
    cols = tuple({**a, **shift(t, d)} for a, t in zip(A, T))
    cols += tuple(shift({k: -a % p for k, a in b.items()}, d) for b in B)
    G = tuple({**block(z, 0, d), **shift(apply(p, Y, block(z, d, 2*d)), d)}
              for z in ker(p, cols))
    return basis(p, G)


def elementary(p, r, blocks):
    """Build elementary diagrams directly in completed Jordan coordinates."""
    n, odd, even, ht, dummy = [], [], [], [], []
    cost = reverse = 0

    def chain(length):
        i = len(n)
        n.extend([unit(j) for j in range(i+1, i+length)]+[{}])
        return i, len(n)-1

    def edges(lst, finite):
        if not lst:
            return []
        seq = [None]+lst+([None] if finite else [])
        return list(zip(seq, seq[1:]))

    for kind, ell, h in blocks:
        no = 1 if ell == inf else ell
        ne = 1 if h == inf else max(h, ell if kind == 'b' else 0)
        pi = min(no, ne) if kind == 'a' else 0
        q = min(no, ne) if kind == 'b' else 0
        reverse += 0 if kind != 'b' else 1 if h == inf else ell
        cost += no+ne-pi+(r-3)*q
        o, e = [], []
        for _ in range(pi+q):
            i, j = chain(r-1 if q else 1)
            e.append(i)
            o.append(j)
        while len(o) < no:  # unmatched odd -> dummy even
            i, _ = chain(1)
            dummy.append(unit(i))
            o.append(i)
        while len(e) < ne:  # unmatched even <- dummy odd
            i, _ = chain(1)
            e.append(i)
        if ne > h:
            ht.append(unit(e[-1]))
        odd.extend(edges(o, ell != inf))
        even.extend(edges(e, h != inf))
    f = len(n)
    check(cost == f, 'completion cost')
    n = tuple(n)
    check(len(basis(p, power(p, n, r-2))) == reverse, 'reverse rank')  # partial permutation

    def pairs(seq):
        return tuple({**(unit(a) if a is not None else {}),
                      **(unit(b+f) if b is not None else {})} for a, b in seq)

    Wp = n+tuple(dummy)
    S = pairs(even)+Wp+tuple(shift(x, f) for x in Wp)
    return n, pairs(odd), S, (), Wp, Wp+tuple(ht), blocks


def direct_sum(N, T, n, t):
    return N+tuple(shift(v,len(N)) for v in n), T+tuple(shift(v,len(T)) for v in t)


def grid(r,s):
    return (tuple(unit(i+1) if i%r<r-1 else {} for i in range(r*s)),
            tuple(unit(i+r) if i+r<r*s else {} for i in range(r*s)))


def mixed_basis(p, N,T):
    d=len(N)
    rng=random.Random(333+d+p)
    C=list(map(unit,range(d)))
    for _ in range(min(16,d)):
        i,j=rng.sample(range(d),2)
        add(p,C[i],rng.randrange(1,p),C[j])
    C=tuple(C)
    D=dual(p,C)
    return mul(p,D,mul(p,N,C)),mul(p,D,mul(p,T,C))


def binary_chain(j):
    N=[{} for _ in range(2*j+1)]
    T=[{} for _ in N]
    for i in range(j):
        T[i]=unit(j+1+i)
        N[i+1]=unit(j+1+i)
    return tuple(N),tuple(T)


def projection(p,J,d):
    C=extend(p,basis(p,J),tuple(map(unit,range(d))))
    D=dual(p,C)
    return tuple(apply(p,C,{i:a for i,a in v.items() if i>=len(basis(p,J))}) for v in D)


def project_edges(p,R,P,Q,d):
    return basis(p, ({**apply(p,P,block(z,0,d)),**shift(apply(p,Q,block(z,d,2*d)),d)} for z in R))


def marked_edges(p,A,B,T,Y,U):
    d=len(A)
    cols=tuple({**shift(a,d),**t} for a,t in zip(A,T))+tuple({i:-a%p for i,a in v.items()} for v in B)+tuple(shift(v,d) for v in U)
    return basis(p,({**apply(p,A,block(z,0,d)),**shift(apply(p,Y,block(z,d,2*d)),d)} for z in ker(p,cols)))


def alternating_edges(p,A,T,U):
    d=len(A)
    return basis(p,({**apply(p,A,block(z,0,d)),**shift(apply(p,T,block(z,0,d)),d)} for z in ker(p,A+U)))


def axes(p,R,d):
    return tuple(block(z,0,d) for z in R),tuple(block(z,d,2*d) for z in R)


def inverse(p,R,J,d):
    a,b=axes(p,R,d)
    return basis(p,mul(p,a,first(p,ker(p,b+J),len(R))))


def binary_profile(p,D,G,d,rounds):
    a,b=axes(p,D,d)
    c,e=axes(p,G,d)
    B=intersect(p,mul(p,e,ker(p,c)),a)
    A=intersect(p,mul(p,b,ker(p,a)),c)
    ZA=ZB=()
    den={}
    for m in range(1,2*rounds+1):
        ZA,ZB=inverse(p,G,ZB,d),inverse(p,D,ZA,d)
        den[m]=intersect(p,B,ZB) if m%2 else intersect(p,A,ZA)
    return B,A,den


def graph_binary(p,A,B,T):
    return basis(p,({**v,**shift(apply(p,T,v),len(A))} for v in target(p,A,B,T)))


def direct_check(p,r,s,N,T,negative=False):
    d=len(N)
    X,Y,L=power(p,N,r-1),power(p,T,s-1),power(p,N,r-2)
    check(not any(mul(p,N,X)+mul(p,T,Y)) and mul(p,N,T)==mul(p,T,N),'module identities')
    U=basis(p,Y)
    J=basis(p,mul(p,N,U)); Q=projection(p,J,d)
    Jx=basis(p,mul(p,X,U)); P=projection(p,Jx,d)
    check(len(Jx)>0,'missing full first-action block')
    rounds=3
    if s==2:
        D=project_edges(p,alternating_edges(p,N,T,U),Q,P,d)
        G=project_edges(p,alternating_edges(p,X,T,U),P,Q,d)
        o,e,den=binary_profile(p,D,G,d,rounds)
        graphs=[graph_binary(p,N,X,T),graph_binary(p,X,N,T)]
        proj=[P,Q]
    else:
        R=project_edges(p,marked_edges(p,X,N,T,Y,U),P,P,d)
        S=project_edges(p,marked_edges(p,N,X,T,Y,U),Q,Q,d)
        W=basis(p,mul(p,P,mul(p,Y,ker(p,N))))
        Wp=basis(p,mul(p,Q,mul(p,Y,ker(p,X))))
        C=basis(p,mul(p,Q,intersect(p,U,mul(p,N,ker(p,T)))))
        o,od=profile(p,d,R,W,(),rounds)
        e,ed=profile(p,d,S,Wp,C,rounds)
        den={m:(od if m%2 else ed)[(m-1)//2] for m in range(1,2*rounds+1)}
        graphs=[correspondence(p,N,X,T,Y),correspondence(p,X,N,T,Y)]
        proj=[Q,P]
    graphs=[project_edges(p,G,power(p,N,0),proj[i],d) for i,G in enumerate(graphs)]
    image={}
    dims=[]
    prev=differential(p,N,X,T,Y,0)
    for m in range(1,2*rounds+1):
        F=target(p,X if m%2 else N,N if m%2 else X,T)
        G=graphs[m%2]
        B=o if m%2 else e
        equal(p,first(p,G,d),F,'left projection')
        equal(p,tuple(block(z,d,2*d) for z in G),B,'right projection')
        curr=differential(p,N,X,T,Y,m)
        check(not any(mul(p,curr,prev)), "tensor differential square")
        prev=curr
        image[m]=first(p,ker(p,curr),d)
        right=tuple(block(z,d,2*d) for z in G)
        coeff=first(p,ker(p,right+den[m]),len(G))
        equal(p,first(p,mul(p,G,coeff),d),image[m],'compressed restriction kernel')
        dims.append(len(F)-len(image[m]))
    if negative:
        check(not any(dims),'false claim: full first-action block forces zero defect')
    I=power(p,N,0)
    for m in range(1,2*rounds+1):
        for step in (1,2):
            j=m+step
            if j>2*rounds: continue
            c=L if step==1 and m%2 else I
            a=L if step==1 and ((m%2==1)==(s==2)) else I
            a=mul(p,proj[j%2],a)
            check(subset(p,mul(p,a,den[m]),den[j]),"compressed denominator transport")
            check(subset(p,mul(p,c,image[m]),image[j]),"tensor denominator transport")
            out=project_edges(p,graphs[m%2],c,a,d)
            check(subset(p,out,graphs[j%2]+tuple(shift(v,d) for v in den[j])),'compressed cup graph')
    return dims


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--negative-control',action='store_true')
    args=parser.parse_args()
    cases=[]
    for r in (2,4,8):
        N,T=binary_chain(4)
        g,h=grid(r,2)
        cases.append((2,r,2,*direct_sum(N,T,g,h)))
    for p,r,s in ((2,2,4),(2,4,4),(3,3,3),(3,3,9),(5,5,5)):
        if r==2:
            # N=Y on a single T-block, a persistent odd defect.
            T=tuple(unit(i+1) if i<s-1 else {} for i in range(s))
            N=power(p,T,s-1)
        else:
            n,R,S,W,Wp,C,_=elementary(p,r,[('b',2,1)])
            N,T=realize(p,r,s,n,basis(p,R),basis(p,S),basis(p,W),basis(p,Wp),basis(p,C))
        g,h=grid(r,s)
        cases.append((p,r,s,*direct_sum(N,T,g,h)))
    if args.negative_control:
        p,r,s,N,T=cases[0]
        direct_check(p,r,s,*mixed_basis(p,N,T),negative=True)
        sys.exit(2)
    for p,r,s,N,T in cases:
        dims=direct_check(p,r,s,*mixed_basis(p,N,T))
        check(any(dims),'all defects vanished')
        print('PASS p=%d r=%d s=%d full-r block, mixed basis, dimensions %s' %(p,r,s,dims))
    print('PASS %d coefficient modules, degrees 1..6, alpha and u graphs' %len(cases))


if __name__=='__main__':
    try:
        main()
    except ValueError as error:
        sys.exit('FAIL: %s' %error)
