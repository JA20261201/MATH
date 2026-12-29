"""Exact, finite diagnostic for the ternary pencil; not a global rank proof."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod

words = list(product(range(3), repeat=3))
dim = (3, 3, 3, 2)

def rank(A, modulus=0):
    if modulus:
        A = [[int(x) % modulus for x in row] for row in A]
    else:
        A = [[F(x) for x in row] for row in A]
    r = 0
    for j in range(len(A[0])):
        i = next((k for k in range(r, len(A)) if A[k][j]), None)
        if i is None:
            continue
        A[r], A[i] = A[i], A[r]
        z = pow(A[r][j], -1, modulus) if modulus else 1 / A[r][j]
        A[r] = [(x*z) % modulus if modulus else x*z for x in A[r]]
        for i in range(r+1, len(A)):
            z = A[i][j]
            if z:
                A[i] = [(x-z*y) % modulus if modulus else x-z*y for x,y in zip(A[i], A[r])]
        r += 1
        if r == len(A):
            break
    return r

def array(d,b,c):
    T = {}
    for i in range(3):
        T[i,i,i,0] = d[i]
        T[i,(i+1)%3,(i-1)%3,1] = b[i]
        T[i,(i-1)%3,(i+1)%3,1] = c[i]
    return T

def flatten(T, I):
    J = tuple(i for i in range(4) if i not in I)
    rows = list(product(*(range(dim[i]) for i in I)))
    cols = list(product(*(range(dim[i]) for i in J)))
    A = [[0]*len(cols) for _ in rows]
    rm,cm = {w:i for i,w in enumerate(rows)},{w:i for i,w in enumerate(cols)}
    for w,v in T.items():
        A[rm[tuple(w[i] for i in I)]][cm[tuple(w[i] for i in J)]] = v
    return A

def graph(T):
    # For each ordinary pair, obtain its literal pair-image constraints.
    G=[]; edges=[]
    for I in combinations(range(3),2):
        A=flatten(T,I)
        unused=next(i for i in range(3) if i not in I)
        for j in range(len(A[0])):
            nz=[i for i in range(9) if A[i][j]]
            if len(nz)!=2:
                continue
            x,y=nz
            assert (x//3,x%3)==(y%3,y//3)
            for a in range(3):
                u=[0]*3; v=[0]*3
                u[unused]=v[unused]=a
                u[I[0]],u[I[1]]=divmod(x,3)
                v[I[0]],v[I[1]]=divmod(y,3)
                p,q=words.index(tuple(u)),words.index(tuple(v))
                row=[0]*27
                row[p]=A[y][j]; row[q]=-A[x][j]
                G.append(row); edges.append((p,q))
    assert len(G)==27 and len(set(tuple(sorted(e)) for e in edges))==27
    return G

def check(d,b,c):
    T=array(d,b,c)
    for I in combinations(range(4),2):
        assert rank(flatten(T,I))==6
    G=graph(T)
    assert 27-rank(G)==(10 if prod(b)==prod(c) else 4)
    for p in (3,5,7,11):
        if prod(d+b+c)*(prod(b)-prod(c))%p:
            assert 27-rank(G,p)==4

if __name__=='__main__':
    n=0
    for bits in product((-1,1),repeat=6):
        check([2,3,5],list(bits[:3]),list(bits[3:])); n+=1
    for b in product((1,2,3),repeat=3):
        for c in ((1,1,prod(b)),(1,1,prod(b)+1),(2,3,5)):
            check([2,3,5],list(b),list(c)); n+=1
    lifts=0
    from math import gcd
    for Q in range(2,13):
        units=[a for a in range(1,Q) if gcd(a,Q)==1]
        for b0,b1,b2,c0,c1 in product(units,repeat=5):
            c2=prod((b0,b1,b2))*pow(c0*c1,-1,Q)%Q
            t=b2*pow(c0*c1,-1,Q)%Q
            assert t and c2 and (b0*b1*t-c2)%Q==0
            assert (c0*c1*t-b2)%Q==0
            assert b0*b1*c0*c1*t==c0*c1*b0*b1*t
            lifts+=1
    print(f'Weighted ternary pencil: {n} exact rational cases, six pair ranks and weighted graph defects; {lifts} unit congruence lift identities passed.')
