"""Reconstructed independent full-support and exact reverse-pivot
one-puncture E<=3 audit. Pencil is (F0-F1,F0-F2), with reversed axis
layout and independent column ordering. No imported support/sign data.
"""
from itertools import combinations,product
from collections import Counter
G=list(product(range(3),repeat=4))
code=[(a,b,(a+b)%3,(a+2*b)%3) for a,b in product(range(3),repeat=2)]
I={z:i for i,z in enumerate(G)}
cuts=[]
for k in (1,2,3):
    P=(0,k); C=tuple(i for i in range(4) if i not in P)
    l={tuple(z[i] for i in P):i for i,z in enumerate(code)}
    r={tuple(z[i] for i in C):i for i,z in enumerate(code)}
    cuts.append([(l[tuple(z[i] for i in P)],r[tuple(z[i] for i in C)]) for z in G])
supports=list(combinations(range(81),3)); counts=[len(supports)]
for lab in cuts:
    supports=[s for s in supports if len({j for i in s for j in lab[i]})==6 and
              all(0 not in lab[i] for i in s)]
    counts.append(len(supports))
assert counts==[85320,3360,296,8]
assert supports==[(13,46,61),(16,38,66),(17,34,78),(22,39,59),(23,51,73),(26,32,65),(35,37,48),(58,69,74)]
print('Full 81-choose-3 and three exact label screens:',counts,supports)
restricted=[p for p in range(81) if all(0 not in L[p] for L in cuts)]
S=list(combinations(restricted,3)); C=[len(restricted),len(S)]
for lab in cuts:
    S=[s for s in S if len({j for i in s for j in lab[i]})==6]
    C.append(len(S))
assert S==supports and C==[48,17296,1248,192,8]
print('Separate common nondeleted-label entrance check:',C)
T={I[z]:1 for z in code[1:]}
triples=list(product(range(3),repeat=3)); row={z:i for i,z in enumerate(triples)}
# (replacement, omitted label, pair index, old label)
cc={z:i for i,z in enumerate(product(range(3),repeat=4))}
def pencil(entries,omit):
    axes=tuple((omit+i)%4 for i in (3,2,1))
    K=[[0]*81 for _ in range(54)]
    for k,v in entries.items():
        z=G[k]; a=[z[j] for j in axes]
        for s in range(3):
            for new in range(3):
                u=a[:]; u[s]=new; r=row[tuple(u)]
                c=cc[(new,z[omit],s,a[s])]
                if s==0: K[r][c]+=v; K[r+27][c]+=v
                elif s==1: K[r][c]-=v
                else: K[r+27][c]-=v
    return K
def unit_eliminate(A,L=None):
    # Reverse unit pivot order. All operations are unimodular over Z.
    n,m=len(A),len(A[0]); k=0
    while k<min(n,m):
        piv=next(((i,j) for j in range(m-1,k-1,-1)
                       for i in range(n-1,k-1,-1) if abs(A[i][j])==1),None)
        if piv is None: break
        i,j=piv; p=A[i][j]; arrays=(A,L) if L is not None else (A,)
        for M in arrays:
            M[k],M[i]=M[i],M[k]
            for r in M: r[k],r[j]=r[j],r[k]
            if p<0: M[k]=[-x for x in M[k]]
        for i in range(k+1,n):
            u=A[i][k]
            if u:
                for M in arrays: M[i]=[x-u*y for x,y in zip(M[i],M[k])]
        for j in range(k+1,m):
            u=A[k][j]
            if u:
                for M in arrays:
                    for r in M: r[j]-=u*r[k]
        k+=1
    return k
result=Counter()
for s in supports:
    const=[omit for omit in range(4) if len({G[i][omit] for i in s})==1]
    assert len(const)==1
    omit=const[0]; counts=Counter()
    for signs in product((-1,1),repeat=3):
        A=pencil(dict(zip(s,signs)),omit); L=pencil(T,omit)
        a=unit_eliminate(A,L)
        assert a==24 and all(v==0 for r in A[a:] for v in r[a:])
        D=[r[a:] for r in L[a:]]
        d=unit_eliminate(D)
        counts[a,d]+=1; result[a,d]+=1
    print('Support',s,'constant omitted slot',omit,'unit counts',sorted(counts.items()))
assert result=={(24,18):64},result
print('PASS: each of the 64 signed candidates, omitting its unique constant slot, has unit chart rank >=42 for every integer Q>=2.')
