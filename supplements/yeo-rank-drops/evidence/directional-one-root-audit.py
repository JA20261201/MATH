"""Cycle 83: two-sided dyadic enclosures of squared transfer-volume upper bounds.
Python 3 standard library. No floating-point, log, outward approximate integer
arithmetic or expected winning rank is needed for comparisons.
"""
from fractions import Fraction as Q
from math import isqrt
UNIT = 1 << 32

def interval(R,r):
    D = R-16
    if r == 1:
        return (Q(R**2*D),)*2
    n = r-1
    k = R*n
    L = isqrt(k*UNIT**2)
    U = L if L*L==k*UNIT*UNIT else L+1
    a = [Q(D, n*n)*(R+16*n+8*Q(z,UNIT)) for z in (L,U)]
    if R >= 16*r:
        c = (R*D)*Q(R,r)**r
    else:
        p = 2*n
        peak = lambda j: Q(j,p+j)**j*Q(p,p+j)**p
        c = 16*Q(D,n)**n*D*(16*peak(1)+D*peak(2))
    return tuple(c*v**n for v in a)

def exp_gt(v):
    s, t = v.numerator, v.denominator
    e=s.bit_length()-t.bit_length()
    return e+int((s>=t<<e) if e>=0 else (s<<(-e)>=t))

if __name__ == '__main__':
    print('H R rank-range unique-maximizer strict-exponent threshold conclusion')
    for H in [3,4,5]:
        for R in range(15*H+1,16*H):
            v={r:interval(R,r) for r in range(1,5*R)}
            winner=max(v,key=lambda r:v[r][0])
            assert all(x[1]<v[winner][0] for r,x in v.items() if r!=winner)
            lo,hi=map(exp_gt,v[winner])
            assert lo==hi
            print(H,R,f'1..{5*R-1}',winner,hi,64*H,('excluded' if hi<=64*H else 'not excluded'))
