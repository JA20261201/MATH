#!/usr/bin/env python3
"""Fixed witness only: every actual mod-four coefficient; no search or solver."""
import ring4 as R
from itertools import product,combinations,combinations_with_replacement,permutations
from collections import Counter

n=6
t=[64,114,117,110,0,1,180,159]
h=[20,53,60,31,3,1,41,43]
AM=0x100249020193c64190dcf
HM=0xe9140c201000001b9e88020a42004a2f623a80823015f5cee547742cc6774372acb2e486ee3ed75f1d08f40041c38e93417eae2f8b33a5e2e622e658e3cbf2f2644041b0efe13ab1d8bf4eb376
W=list(product(range(n),repeat=4))
J=list(combinations(range(8),3))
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

assert len({R.red(x) for x in t})==8 and all(R.red(x) for x in h)
frob=[t.index(R.sigma(x)) for x in t]
assert all(R.sigma(h[i])==h[frob[i]] for i in range(8))
assert [R.total(h[i:j]) for i,j in ((0,4),(4,6),(6,8))]==[0,0,0]
assert poly_root(t[:4])==[1,1,3,3,1]
assert poly_root(t[4:6])==[0,3,1]
assert poly_root(t[6:8])==[1,1,1]
p=poly_root(t)
g=[R.total(R.mul(h[j],poly_root([t[i] for i in range(8) if i!=j])[k]) for j in range(8)) for k in range(8)]
assert g[-1]==0 and all(x<4 for x in g)
print("t/h packed",t,h,"Frobenius",frob,"g ascending",g)

L=[poly_root([t[i] for i in range(8) if i not in I]) for I in J]
wt=[R.mul(R.prod(R.pow(R.sub(t[i],t[j]),2) for i,j in combinations(I,2)),R.prod(h[i] for i in I)) for I in J]
cov=[[R.div(R.pow(t[i],k),R.mul(h[i],R.prod(R.sub(t[i],t[j]) for j in range(8) if i!=j))) for k in range(n)] for i in range(8)]
for q,I in enumerate(J):
    qnew=J.index(tuple(sorted(frob[i] for i in I)))
    assert R.sigma(wt[q])==wt[qnew] and [R.sigma(x) for x in L[q]]==L[qnew]
    for s,l in enumerate(L):
        assert R.mul(wt[q],R.prod(R.dot(cov[j],l) for j in I))==(3 if q==s else 0)
assert all([R.sigma(x) for x in cov[i]]==cov[frob[i]] for i in range(8))
print("unit interpolation",len(J)**2,"diagonal -1 checks PASS")

# Direct actual symmetric global first moment, no embedded recipe and no solver.
SA={w:(AM>>idx[tuple(sorted(w))])&1 for w in W}
assert all(SA[w]==SA[tuple(sorted(w))] for w in W)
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


a=transfer(SA)
def shear(mask,w):
    return sum((mask>>ix[(k,w[k],tuple(sorted(w[:k]+w[k+1:])))]&1) for k in range(4))
AA=[]
for w in W:
    aa=R.total(R.mul(c,R.prod([v[w[0]],R.neg(v[w[1]]),l[w[2]],l[w[3]]])) for c,v,l in zip(wt,a,L))
    assert aa<4 and (aa-shear(HM,w))%2==0
    AA.append((aa-shear(HM,w))//2)
print("common global A actual transfer and all1296 self mod2 PASS")
CASES=[
    ([0x0, 0x0, 0x14fcead40, 0x14fcead40],
     0x450009201240200d324e911b04200ef5abb11c93182a23bfc1c16a18745866d64d78a645f34b0d92db29d7f1d15ae356e453b4d662e533c9c360c836ef58c9877ca4b868c1d63b39f2cb1fd84a, 0x0),
    ([0x0, 0x1129c2a86e, 0x10660c052e, 0x14fcead40],
     0x43001201a0000081e0620140200460d05501f23000201028c0b68004e3e052c142c4000000000000000480480021040201990c2111f4020f59ee6620d2030bc969ca2068a80496b11bd36fd50cc6c82aed6bf16c07c412095be1fc59cecd6f0a17cf8dcb7e9acd06109d79a015393a645feaffa34a232, 0x7ff),
    ([0x0, 0x227f7f6919, 0x2330b1c459, 0x14fcead40],
     0x20024400063203a01060000c2e03580d3400021900d40e5a800c0c030c1c6ec000000000000000413489201044009a3a8c030e6600b38721a28ef20067fb083a9fc0081a4cd376c4fea0f44449cbe4de20b45e94b3ac936a4bf8d25680453510c6cbc102e717a2e71e52b5a2c38db4e85bc00c29, 0x1377),
    ([0x0, 0x312682689f, 0x30694cc5df, 0x14fcead40],
     0x4c1000200a44004a220680186400081e06781f7000060900d40d7b00082803bc0428000000000000000001108820120000c8144eb30d0200f8b801b18b9638788a9abc9cd1083e4303fd78c2b4c77ea9164a82fa9eb357007d1a4e3d3a401dbd92dce04af984624e01b1aa89c4475664e375300152e622, 0x22ed),
    ([0x0, 0x113391d9e0, 0x107c5f74a0, 0x14fcead40],
     0x482400001200004a3800b01c06004a1800b00d67000004004c0849804a1a059c0c6a8000000000000000ec2088001800004ab4cb82162020e445045897f70002b71582cc33b06219045c178e3855009e2dc7b9b9be3a3b9bbf8a541e12bc12700c435ec35085db88cfdd98a684287819c590932f3f3b09, 0x4a65),
]
Is=list(combinations(range(n),4))
def dualrank(p):
    rows=[0]*6
    for k,I in enumerate(Is):
        if p>>k&1:
            i,j=[i for i in range(n)if i not in I];rows[i]|=1<<j;rows[j]|=1<<i
    piv={}
    for a in rows:
        while a:
            i=a.bit_length()-1
            if i not in piv:piv[i]=a;break
            a^=piv[i]
    return len(piv)

def check(BM,JM,par):
    omega={I for i,I in enumerate(Is)if par>>i&1}
    B=[{w:(mask>>idx[tuple(sorted(w))])&1 for w in W} for mask in BM]
    evens=0
    for mon in M4:
        if all(k%2==0 for k in Counter(mon).values()):
            total=sum(B[k][mon] for k in range(4));assert total%2==0
            for w in set(permutations(mon)):B[-1][w]-=total
            evens+=1
    assert evens==21
    common={}
    for w in W:
        value=sum(b[w] for b in B)
        singles=[i for i,v in Counter(w).items() if v==1]
        assert not value or singles
        common[w]=(-value if value and w[0]==min(singles) else 0)
    for w in W:
        assert sum(B[j][w]+common[(w[j],)+w[:j]+w[j+1:]] for j in range(4))==0
    

    b=[transfer(z) for z in B];c=transfer(common)
    # Actual mixed coefficient with integer sign; its companion common shear
    # and self-b are integral since all ingredients are integral.
    for k,w in enumerate(W):
        ab=R.total(R.prod([wt[q],(a[q][w[i]] if i==0 else R.neg(a[q][w[i]])),
                         b[j][q][w[j]],*(L[q][w[l]]for l in range(4)if l not in(i,j))])
                   for q in range(len(J))for i in (0,1)for j in range(4)if i!=j)
        assert ab<4
        target=int(tuple(sorted(w))in omega and sum(w[i]>w[j]for i,j in combinations(range(4),2))%2)
        assert (AA[k]+ab+shear(JM,w))%2==target,(par,w)
    print("fixed common-self target",hex(par),"dual rank",dualrank(par),"actual transfer/1296 half-self+mixed/even21 PASS",flush=True)

for BM,JM,par in CASES:check(BM,JM,par)
from functools import reduce
from operator import xor
basis=[c[2]for c in CASES[1:]]
span={reduce(xor,[b for i,b in enumerate(basis)if m>>i&1],0)for m in range(16)}
assert len(span)==16
print("explicit exterior basis",list(map(hex,basis)),"rank distribution",dict(sorted(Counter(map(dualrank,span)).items())))
