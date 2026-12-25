from itertools import combinations,product
from math import gcd
from random import Random
def det(a):
    if not a:return 1
    if len(a)==1:return a[0][0]
    return sum((-1)**j*a[0][j]*det([r[:j]+r[j+1:] for r in a[1:]]) for j in range(len(a)))
def val(x):
    return (abs(x)&-abs(x)).bit_length()-1
def smithval(a):
    n=len(a); old=1; out=[]
    for k in range(1,n+1):
        q=0
        for I in combinations(range(n),k):
            for J in combinations(range(n),k):
                q=gcd(q,det([[a[i][j] for j in J] for i in I]))
        if q==0: return out+[None]*(n-k+1)
        assert q%old==0
        out.append(val(q//old));old=q
    return out
def rk(a):
    n,m=len(a),len(a[0])
    return max([0]+[k for k in range(1,min(n,m)+1) if any(det([[a[i][j] for j in J] for i in I]) for I in combinations(range(n),k) for J in combinations(range(m),k))])
def H(v,t):return sum(t if x is None else min(t,x) for x in v)
def loss(v,b,M):return sum(min(x,b,M-b,M-x) for x in v if x is not None and x<M)
def compose(B,D,U):
    return [r+s for r,s in zip(B,U)]+[[0]*len(B)+r for r in D]
def L(v,b,M):return H(v,M)-H(v,b)
def trial(B,D,U):
    v,w,z=map(smithval,(B,D,compose(B,D,U)));r=rk(U)
    improved=equal=total=0
    for b,M in [(1,2),(1,4),(2,3),(2,4),(2,8),(2,35),(3,4),(3,6),(3,9)]:
        correction=L(z,b,M)-L(v,b,M)-L(w,b,M)
        c=min(b*r,loss(v,b,M),loss(w,b,M))
        assert correction<=c,(B,D,U,b,M,v,w,z,correction,c)
        improved+=c<b*r;equal+=correction==c;total+=1
    return total,improved,equal
counts=[0,0,0]
def add(B,D,U):
    for j,x in enumerate(trial(B,D,U)):counts[j]+=x
for x,y,u in product([0,1,-1,2,-2,4,-4,8,16,2**33,2**34,2**35],repeat=3):
    add([[x]],[[y]],[[u]])
rng=Random(7272)
values=[0,0,0,1,-1,2,-2,4,-4,8,-8,16,2**34,2**35]
for _ in range(500):
    n,m=rng.choice([(1,2),(2,1),(2,2)])
    def mat(n,m):return [[rng.choice(values) for _ in range(m)] for _ in range(n)]
    add(mat(n,n),mat(m,m),mat(n,m))
print(f"PASS exact Smith minor test: {counts[0]} comparisons, {counts[1]} strictly sharper cross upper bounds, {counts[2]} attained bounds.")
