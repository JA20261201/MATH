#!/usr/bin/env python3
"""Fixed witness only: every actual mod-four coefficient; no search or solver."""
import ring4 as R
from itertools import product,combinations,combinations_with_replacement,permutations
from collections import Counter

n=4
t=[64,114,117,110,0,1]
h=[28,21,54,61,3,1]
AM=0x1236
BM=[0,0xb860,0x456,0x54]
HM=0x400007422859dec684b982570e5bca7e7f5
JM=0x400e0800608000000283084a0c4b1c804236d1476408e259b63c
omega={(0,1,2,3)}
W=list(product(range(n),repeat=4))
J=list(combinations(range(6),3))
M4=list(combinations_with_replacement(range(n),4))
M3=list(combinations_with_replacement(range(n),3))
idx={x:i for i,x in enumerate(M4)}
labels=[(h,a,m) for h in range(4) for a in range(n) for m in M3]
ix={k:i for i,k in enumerate(labels)}

def poly_mult(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]=R.add(v[i+j],R.mul(x,y))
    return v

def poly_root(nodes):
    p=[1]
    for x in nodes:p=poly_mult(p,[R.neg(x),1])
    return p

assert len({R.red(x) for x in t})==6 and all(R.red(x) for x in h)
frob=[t.index(R.sigma(x)) for x in t]
assert all(R.sigma(h[i])==h[frob[i]] for i in range(6))
assert [R.total(h[i:j]) for i,j in ((0,4),(4,6))]==[0,0]
assert poly_root(t[:4])==[1,1,3,3,1]
assert poly_root(t[4:])==[0,3,1]
p=poly_root(t)
g=[R.total(R.mul(h[j],poly_root([t[i] for i in range(6) if i!=j])[k]) for j in range(6)) for k in range(6)]
assert g[-1]==0 and all(x<4 for x in g)
assert g==[1,3,0,0,1,0]
print("t/h packed",t,h,"Frobenius",frob,"g ascending",g)

L=[poly_root([t[i] for i in range(6) if i not in I]) for I in J]
wt=[R.mul(R.prod(R.pow(R.sub(t[i],t[j]),2) for i,j in combinations(I,2)),R.prod(h[i] for i in I)) for I in J]
cov=[[R.div(R.pow(t[i],k),R.mul(h[i],R.prod(R.sub(t[i],t[j]) for j in range(6) if i!=j))) for k in range(n)] for i in range(6)]
Psi=[[0,0,0,1],[0,0,1,0],[0,1,0,0],[1,0,0,3]]
Pinv=R.matinv(Psi)
L=[R.matvec(Psi,l) for l in L]
cov=[[R.dot(a,[Pinv[k][j]for k in range(4)])for j in range(4)] for a in cov]
for q,I in enumerate(J):
    qnew=J.index(tuple(sorted(frob[i] for i in I)))
    assert R.sigma(wt[q])==wt[qnew] and [R.sigma(x) for x in L[q]]==L[qnew]
    for s,l in enumerate(L):
        assert R.mul(wt[q],R.prod(R.dot(cov[j],l) for j in I))==(3 if q==s else 0)
assert all([R.sigma(x) for x in cov[i]]==cov[frob[i]] for i in range(6))
print("unit interpolation",len(J)**2,"diagonal -1 checks PASS")

# Direct actual symmetric global first moment, no embedded recipe and no solver.
SA={w:(AM>>idx[tuple(sorted(w))])&1 for w in W}
assert all(SA[w]==SA[tuple(sorted(w))] for w in W)
B=[{w:(mask>>idx[tuple(sorted(w))])&1 for w in W} for mask in BM]
evens=0
for mon in M4:
    if all(k%2==0 for k in Counter(mon).values()):
        total=sum(B[k][mon] for k in range(4));assert total%2==0
        for w in set(permutations(mon)):B[-1][w]-=total
        evens+=1
assert evens==10
common={}
for w in W:
    value=sum(b[w] for b in B)
    singles=[i for i,v in Counter(w).items() if v==1]
    assert not value or singles
    common[w]=(-value if value and w[0]==min(singles) else 0)
for w in W:
    assert sum(B[j][w]+common[(w[j],)+w[:j]+w[j+1:]] for j in range(4))==0

def transfer(S):
    terms=[(w,v%4) for w,v in S.items() if v%4]
    out=[]
    for I in J:
        x=[0]*n
        for w,v in terms:
            c=R.mul(v,R.prod(cov[j][k] for j,k in zip(I,w[1:])))
            x[w[0]]=R.sub(x[w[0]],c)
        out.append(x)
    for q,I in enumerate(J):
        qnew=J.index(tuple(sorted(frob[j] for j in I)))
        assert [R.sigma(x) for x in out[q]]==out[qnew]
    for w in W:
        x=R.total(R.mul(c,R.prod([a[w[0]],*(l[k] for k in w[1:])])) for c,a,l in zip(wt,out,L))
        assert x==S[w]%4
    return out

a=transfer(SA);b=[transfer(z) for z in B];c=transfer(common)
print("six actual global transfer tables:",6*len(W),"cells PASS; all-even gate",evens,"and exact common first cancellation PASS")
assert all(len(x)==n for x in a)
ds=[[v,[R.neg(x) for x in v],[0]*n,[0]*n] for v in a]
def shear(mask,w):
    return sum((mask>>ix[(k,w[k],tuple(sorted(w[:k]+w[k+1:])))])&1 for k in range(4))
# Direct expansion in every original word, no projection/quotient.
counts=[0,0,0]
for w in W:
    aa=R.total(R.mul(c,R.prod([v[w[0]],R.neg(v[w[1]]),l[w[2]],l[w[3]]])) for c,v,l in zip(wt,a,L))
    ab=0;ac=0;bb=0
    for q,(c0,l,d) in enumerate(zip(wt,L,ds)):
        z=[[R.add(x,y) for x,y in zip(b[j][q],c[q])] for j in range(4)]
        for i in (0,1):
            for j in range(4):
                if i==j:continue
                pref=R.prod([c0,d[i][w[i]],*(l[w[k]] for k in range(4) if k not in (i,j))])
                ab=R.add(ab,R.mul(pref,b[j][q][w[j]]))
                ac=R.add(ac,R.mul(pref,c[q][w[j]]))
        for i,j in combinations(range(4),2):
            bb=R.add(bb,R.prod([c0,z[i][w[i]],z[j][w[j]],*(l[w[k]] for k in range(4) if k not in (i,j))]))
    assert aa<4 and ab<4 and ac<4 and bb<4
    H=shear(HM,w);J0=shear(JM,w)
    assert (aa-H)%2==0
    target=int(tuple(sorted(w)) in omega and sum(w[i]>w[j] for i,j in combinations(range(4),2))%2)
    assert (((aa-H)//2)+ab+J0)%2==target, (w,aa,H,ab,J0,target)
    counts[0]+=1;counts[1]+=1;counts[2]+=target
print("ALL fixed n4 zero-mass two-port Qaa mod2 and half-self+mixed mod4 checks",counts,"PASS")
print("All Qbb and common mixed coefficients integral base ring; no rank search.")
