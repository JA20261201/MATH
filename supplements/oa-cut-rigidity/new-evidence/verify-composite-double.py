#!/usr/bin/env python3
from itertools import product
from fractions import Fraction
from math import prod,gcd

code={(i,j,(i+j)%3,(i+2*j)%3) for i,j in product(range(3),repeat=2)}
words=list(product(range(3),repeat=4))
pairs=[((0,0,0,0),(0,1,1,2)),
       ((1,0,1,1),(2,0,2,2)),
       ((1,1,2,0),(2,2,1,0))]
for h in [1,2,3,10,100]:
    a,b=4*h,6*h+1
    d=a*b;Q=2*d;M1=2*a*a;M2=b*b
    assert gcd(M1,M2)==1 and M1*M2==d*Q
    for j in [1,3]:
        used=set();factors=[]
        for u,v in pairs[:j]:
            assert u in code and v in code and not ({u,v}&used)
            used|={u,v}
            varying=[i for i in range(4) if u[i]!=v[i]]
            D=len(varying)
            L=pow(M1**(D-1),-1,M2);K=pow(M2**(D-1),-1,M1)
            factors.append((u,v,varying[-1],L,K))
        E=0
        for w in words:
            scaledA=d*int(w in code-used);R=0
            for u,v,last,L,K in factors:
                S=prod(1 if w[i]==u[i]==v[i] else
                       M1*(L if i==last else 1) if u[i]!=v[i] and w[i]==u[i] else
                       M2*(K if i==last else 1) if u[i]!=v[i] and w[i]==v[i] else 0
                       for i in range(4))
                scaledA+=S
                if w==u:R+=M1-d
                if w==v:R+=M2-d
            B,rem=divmod(scaledA-d*int(w in code)-R,d*Q)
            assert rem==0
            assert Fraction(scaledA,d)==int(w in code)+Q*B+Fraction(R,d)
            E+=R*R
        assert E==j*((M1-d)**2+(M2-d)**2)<j*d*d
        print(f'h={h}, d={d}, Q={Q}, j={j}: all 81 entries integer-correction verified, energies {E}<{j*d*d}, CP at most {9-j}')
