"""Independent certificate: exact comparison in Q(sqrt(R*(r-1))), no logarithms or numerical roots."""
from fractions import Fraction as F
from math import isqrt

def power(a,b,k,n):
    u,v=1,0
    while n:
        if n%2:
            u,v=u*a+v*b*k,u*b+v*a
        a,b=a*a+b*b*k,2*a*b
        n//=2
    return u,v

def cap(R,r,sharper):
    D=R-16
    if r==1: return F(R*R*D),0,0
    h=r-1
    k=R*h
    aa,bb=power(16*h+R,8,k,h)
    # (4*sqrt(D/h)+sqrt(R*D)/h)^(2h)
    pref=R*D*F(D,h*h)**h
    if R>=16*r: pref*=F(R,r)**r
    else:
        # v=||Uz||² <= u=||U||². Remove v from both W' Frobenius sums.
        # For u>=v and h>=D/16, (16+u)(D-u)^h <= (16+v)(D-v)^h.
        # Relative to R D, combine v(16+v)(1−v/D)^(2h).
        n=2*h
        c1=F(n**n,(n+1)**(n+1))
        c2=F(4*n**n,(n+2)**(n+2))
        pref*=16*F(D,h)**h*(F(16,R)*c1+F(D,R)*c2)
    return aa*pref,bb*pref,k

def smaller(x,y):
    u,v,k=x
    d=y-u
    return d>0 and (d*d)>v*v*k


def bitcap(x):
    a,b,k=x
    # Handle quantities <1 as exponent 0 (enough for upper-certificate display).
    lo=-1
    square_upper=isqrt(k)+1
    z=a+b*square_upper
    hi=max(1,z.numerator.bit_length()-z.denominator.bit_length()+3)
    assert smaller(x,2**hi)
    while hi-lo>1:
        m=(hi+lo)//2
        if smaller(x,2**m):hi=m
        else:lo=m
    return hi



cases=[(3,46,163),(3,47,168),(4,61,239),(4,62,244),(4,63,249),(5,76,315),(5,77,320),(5,78,325),(5,79,330)]
for H,R,want in cases:
    vals=[bitcap(cap(R,r,True)) for r in range(1,5*R)]
    bits=max(vals)
    assert bits==want
    print("H R ranks-tested strict-exponent target status",H,R,5*R-1,bits,64*H,"excluded" if bits<=64*H else "not-excluded")
