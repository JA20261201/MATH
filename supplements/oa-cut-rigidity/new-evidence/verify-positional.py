from fractions import Fraction as F
from itertools import product, combinations
from math import prod

def positional(shape, T, Q, r, d):
    words=list(product(*map(range,shape)))
    N=prod(shape)
    strides=[prod(shape[:i]) for i in range(len(shape))]
    exponents={w:sum(a*s for a,s in zip(w,strides)) for w in words}
    assert set(exponents.values())==set(range(N))
    assert r%Q==0 and d%r**(N-1)==0
    la=sum(F(T.get(w,0),r**m) for w,m in exponents.items())
    E=0
    for w,m in exponents.items():
        # Actual rank-one product, independently checked against two-error expansion.
        A=la*prod(r**(a*p) for a,p in zip(w,strides))
        B=sum(F(T.get(v,0)*r**(m-n),Q) for v,n in exponents.items() if n<m)
        R=sum(F(d*T.get(v,0),r**(n-m)) for v,n in exponents.items() if n>m)
        assert (d*A).denominator==B.denominator==R.denominator==1
        assert A==T.get(w,0)+Q*B+F(R,d)
        E+=R*R
    assert E* (r-1)**2 < d*d*sum(z*z for z in T.values())
    assert la!=0
    return F(E,d*d)

code={(i,j,(i+j)%3,(i+2*j)%3) for i,j in product(range(3),repeat=2)}
T={w:1 for w in code}
r=8; Q=2; d=r**80
en=positional([3]*4,T,Q,r,d)
assert en<1
print(f'OLS3: all 81 cells, one actual rank-one term, grid bitlength {d.bit_length()}, energy/d² = {float(en):.12g} < {len(T)}/{(r-1)**2}')
T2={(0,0,0):2,(1,1,1):-3,(1,0,1):4}
r=10
en=positional([2]*3,T2,5,r,r**7)
print(f'Signed tensor: all 8 cells, one actual rank-one term, energy/d² = {float(en):.12g}')

def pair(shape,code,u,v,Q,r,d):
    D=sum(x!=y for x,y in zip(u,v))
    assert d%r**D==0 and r%Q==0
    x=d+d//r**D
    E=0
    cube=set()
    for w in product(*map(range,shape)):
        S=x*prod(1 if a==i else r if a==j else 0 for a,i,j in zip(w,u,v))
        if S:
            cube.add(w)
            m=sum(a==j and i!=j for a,i,j in zip(w,u,v))
            R=d//r**(D-m) if m<D else 0
        else:
            R=0
        scaledA=d*int(w in code-{u,v})+S
        B,rem=divmod(scaledA-d*int(w in code)-R,d*Q)
        assert rem==0
        assert F(scaledA,d)==int(w in code)+Q*B+F(R,d)
        E+=R*R
    assert cube&code=={u,v}
    en=F(E,d*d)
    assert en==(1+F(1,r*r))**D-1
    return en

u=(0,0,0,0);v=(0,1,1,2)
for r,Q in [(4,2),(8,8),(9,3)]:
    en=pair([3]*4,code,u,v,Q,r,r**3)
    assert en<1
    print(f'OLS3 paired construction Q={Q}, d={r**3}, actual 8-term decomposition, energy/d²={en}')
# Prime-field degree-<3 RS OA has distance >=4 and exactly 4 for the pair here.
p=7
code6={tuple((a+b*t+c*t*t)%p for t in range(6)) for a,b,c in product(range(p),repeat=3)}
u=(0,)*6
v=tuple((t*(t-1))%p for t in range(6))
r=4;Q=2
en=pair([p]*6,code6,u,v,Q,r,r**4)
assert en<1
print(f'RS full OA order six, 117649 cells, CP≤342, r={r}, d={r**4}, energy/d²={en}')
