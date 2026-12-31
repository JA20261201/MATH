from itertools import product, combinations
from fractions import Fraction
from math import prod
raw = ["120/010/001/121","320/012/111/021","120/112/310/001","001/001/112/210","023/121/102/210","121/120/100/211"]
terms = [[list(map(int,x)) for x in t.split("/")] for t in raw]
S = {1,5,15,56,76}
T = []; X = []; R = []; B = []
for a,b,c,e in product(range(3), repeat=4):
    i=27*a+9*b+3*c+e
    t=int(c==(a+b)%3 and e==(2*a+b)%3)
    x=sum(prod(v[u] for v,u in zip(z,(a,b,c,e))) for z in terms)
    r=int(i in S)
    assert (x-2*t-r)%4==0
    T.append(t); X.append(x); R.append(r); B.append((x-2*t-r)//4)
assert sum(r*r for r in R)==5
assert min(B)==0 and max(B)==6
N=[X[9*j:9*j+9] for j in range(9)]
def det(M):
    M=[[Fraction(x) for x in r] for r in M]; z=1
    for i in range(len(M)):
        p=next((j for j in range(i,len(M)) if M[j][i]),None)
        if p is None:return 0
        if p!=i:M[i],M[p]=M[p],M[i];z=-z
        f=M[i][i];z*=f
        for j in range(i+1,len(M)):
            f2=M[j][i]/f
            for k in range(i,len(M)):M[j][k]-=f2*M[i][k]
    return z
rows=(0,1,2,3,4,8)
cols=(0,1,2,3,5,6)
d=det([[N[i][j] for j in cols] for i in rows])
assert d==128
print("81 coordinates exact; energy =", len(S), "B range =", (min(B),max(B)), "minor =",d)
