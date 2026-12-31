"""Independent arithmetic verification using multiplication by companion t.
No search, source-candidate list or external symbolic algebra.
"""
from itertools import product
from fractions import Fraction as Q
u=((4,2,-1,2),(2,-2,-1,1),(-1,1,1,0),(0,1,0,0))
a=((0,-1,-1,1),(1,1,1,1),(1,-1,-1,0),(1,1,1,-1))
m=(2,2,1,0);F=(1,0,0,0)
def t(v):
    p,q,r,s=v
    return (s,p-4*s,q+3*s,r+s)
def mul(v,w):
    acc=[0]*4
    for c in w:
        for j in range(4):acc[j]+=c*v[j]
        v=t(v)
    return tuple(acc)
def rank(A):
    a=[list(map(Q,r)) for r in A];r=0
    for j in range(9):
        k=next((i for i in range(r,9) if a[i][j]),None)
        if k is None:continue
        a[k],a[r]=a[r],a[k]
        for i in range(r+1,9):
            f=a[i][j]/a[r][j]
            for b in range(j,9):a[i][b]-=f*a[r][b]
        r+=1
    return r
V=[]
for j in range(4):
    row=[None]*3;row[m[j]]=tuple(3*x for x in a[j])
    i,k=[h for h in range(3) if h!=m[j]]
    row[i]=F;row[k]=u[j];V.append(row)
R={};B={};val={};energy=0
for i,z in enumerate(product(range(3),repeat=4)):
    p=F
    for j in range(4):p=mul(p,V[j][z[j]])
    x=p[0]+p[1]+p[3]+3*int(z==m)
    v=3*int(z[2]==(z[0]+z[1])%3 and z[3]==(z[0]+2*z[1])%3)
    b,r=divmod(x-v+4,9);r-=4
    val[i]=x
    assert x==v+9*b+r
    if r:R[i]=r
    B[i]=b;energy+=r*r
assert energy==9 and max(abs(v) for v in B.values())==288
assert R=={1:1,2:1,10:1,11:-1,17:-1,28:-1,29:-1,34:-1,37:1}
print('81 identities checked; R=',R,'energy=',energy,'max |B|=',max(abs(v) for v in B.values()))
for n in (1,2,3):
    k,l=[j for j in (1,2,3) if j!=n];A=[[0]*9 for _ in range(9)]
    for i,z in enumerate(product(range(3),repeat=4)):A[3*z[0]+z[n]][3*z[k]+z[l]]=val[i]
    assert rank(A)==5
print('all three exact rational cut ranks 5')
