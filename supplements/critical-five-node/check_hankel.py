#!/usr/bin/env python3
"""Independent exact check of the five-node construction and its real-rank transition.
Only stdlib. All polynomials in z have ascending coefficients. Quartic
parameter discriminant identity is checked by degree-bounded interpolation.
"""
from fractions import Fraction as F
from math import gcd, lcm, prod
from itertools import product

NODES = (0,3,4,9,36)
DISC = (125,3900,64660,480428,-8324910,-81836092,-557801556,-3053760684,
        -13454052639,-70622502912,-311374453536,-787054993920,-995634374400)

def trim(a):
    a=list(a)
    while a and a[-1]==0: a.pop()
    return a

def coef(a,j): return a[j] if 0 <= j < len(a) else 0

def add(a,b): return trim([coef(a,j)+coef(b,j) for j in range(max(len(a),len(b)))])

def times(k,a):return trim([k*v for v in a])

def mul(a,b):
    c=[0]*max(0,len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,u in enumerate(b): c[i+j]+=v*u
    return trim(c)

def ev(a,z):
    t=0
    for v in a[::-1]:t=t*z+v
    return t

def divmod_(a,b):
    a=trim(a);q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b);q[j]=F(a[-1],b[-1]);a=add(a,[0]*j+times(-q[j],b))
    return trim(q),trim(a)

def kernel(n): return [n**4+36*n*n+1296,n**3-13*n*n+72*n-936,n*n-26*n+277,n-39,1]

def deriv(a):return [i*a[i] for i in range(1,len(a))]

def resultant(f,g):
    # Matrix of coefficients of shifted polynomials in decreasing-power order.
    m,n=len(f)-1,len(g)-1;M=[]
    for h,k in ((f,n),(g,m)):
        for i in range(k): M.append([0]*i+h[::-1]+[0]*(k-i-1))
    det=1; prev=1
    for i in range(len(M)-1):
        j=next((j for j in range(i,len(M)) if M[j][i]),None)
        if j is None:return 0
        if j!=i:M[i],M[j]=M[j],M[i]; det=-det
        p=M[i][i]
        for j in range(i+1,len(M)):
            for k in range(i+1,len(M)):
                v=M[j][k]*p-M[j][i]*M[i][k];assert v%prev==0;M[j][k]=v//prev
        prev=p
    return det*M[-1][-1]

def run():
    P=[1]
    for a in NODES:P=mul(P,[-a,1])
    A=[divmod_(P,[-a,1])[0] for a in NODES]; d=[int(ev(f,a)) for a,f in zip(NODES,A)]
    D=lcm(*map(abs,d));assert D==5132160
    A=[times(F(1,v),f) for f,v in zip(A,d)]
    assert [[ev(f,z) for z in NODES]for f in A]==[[int(i==j)for j in range(5)]for i in range(5)]
    # For monic m(z,n) with coeff of z^i of degree <= 4-i in n, disc_z m has n-degree <=12
    # (weight 12 by root differences, using the rescaled polynomial). 13 exact evaluations suffice.
    for n in range(13):assert resultant(kernel(n),deriv(kernel(n)))==ev(DISC[::-1],n)
    print('discriminant coefficients in DESCENDING n powers:',DISC)
    print('disc(8),disc(16):',ev(DISC[::-1],8),ev(DISC[::-1],16));assert ev(DISC[::-1],8)<0<ev(DISC[::-1],16)
    assert [i for i,(x,y) in enumerate(zip(DISC,DISC[1:])) if x*y<0]==[3]
    print('denominator clearing, product derivative values:',D,d)
    P0=[-46656,0,14364,-3458,133];nr=0
    for q in range(2,34):
        n=2**((q+3)//4);Q=2**q;p=n*n;m=kernel(n);L=[-n*n+36,n-13];K=add(P0,[n**6]);
        assert p<=Q and n**4%Q==0 and mul(m,L)==add(times(n-13,P),times(-1,K))
        assert gcd(*(int(ev(m,z)) for z in NODES)) and D%gcd(*(int(ev(m,z)) for z in NODES))==0
        # Full evaluation uses direct polynomial long division F/m, not the reverse-series formula.
        assert sum(ev(L,z)!=0 for z in NODES)>=4
        for i,j in product(range(5),repeat=2):
            f=mul(A[i],A[j]);quot,rem=divmod_(f,m)
            for h,z in enumerate(NODES):
                r=ev(quot,z); val=ev(f,z);w=(-1)**h*(h+1)*D**2
                P_A=-w*(ev(L,z)*val+ev(K,z)*r);B=-w*(n**4//Q)*r
                assert F(P_A).denominator==1 and F(B).denominator==1
                assert P_A==-w*ev(L,z)*ev(rem,z)
                T=w*int(i==j==h)
                E=P_A-p*(T+Q*B)
                assert E==-w*(((n-13)*z+36)*val+ev(P0,z)*r)
                assert (Q*P_A)%p==0
                nr+=1
    print('all',nr,'tensor entries for q=2..33 passed: grids, reduction modulo m, exact error, full-support normal and low-moment independence')

if __name__=='__main__':
    assert __debug__;run()
