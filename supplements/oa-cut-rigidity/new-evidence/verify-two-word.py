from itertools import product
from fractions import Fraction
from math import prod

code={(i,j,(i+j)%3,(i+2*j)%3) for i,j in product(range(3),repeat=2)}
u=(0,0,0,0)
v=(0,1,1,2)
assert len(code)==9 and {u,v}<=code
for a,b in __import__('itertools').combinations(range(4),2):
    assert len({(w[a],w[b]) for w in code})==9
for d in [8,16,20,21,32,64,128,256,2**20]:
    Q=2
    a=5 if d==8 else (347*d+250)//500
    vals=(-3,-1,-3,-1) if d==8 else (a-d,3*a-2*d,9*a-6*d,27*a-19*d)
    def rankone(w):
        factors=[(1 if x==u[i] else 3 if x==v[i] else 0) for i,x in enumerate(w)]
        return a*prod(factors)
    E=0
    cube=set()
    for w in product(range(3),repeat=4):
        S=rankone(w)
        scaledA=d*int(w in code-{u,v})+S
        if S:
            cube.add(w)
            n=sum(w[i]==v[i] and u[i]!=v[i] for i in range(4))
            R=vals[n]
        else: R=0
        B,rem=divmod(scaledA-d*int(w in code)-R,d*Q)
        assert rem==0
        assert Fraction(scaledA,d)==int(w in code)+Q*B+Fraction(R,d)
        E+=R**2
    assert cube&code=={u,v}
    assert E<d*d
    if d!=8:
        assert E==Fraction(91,250)*d*d+1000*(a-Fraction(347*d,500))**2
    print(f"d={d},Q={Q}: all 81 entries verified, eight-term CP, integer energy={E} < {d*d}")
