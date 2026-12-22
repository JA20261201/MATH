"""Exact integer coefficient checks. Python 3.10+, no third-party packages."""
from itertools import product
from math import factorial, comb
from collections import defaultdict

def verify(r, cyclic):
    # coordinate -1 is the isolated direction. For the cyclic case use
    # sum_b b^h/r = [r divides h] over r-th roots of unity.
    scale = 1 if cyclic else factorial(r-1)
    def moment(indices,h,weighted):
        if cyclic:
            return int((sum(indices)+h+int(weighted))%r==0)
        if not indices or len(set(indices))==1:
            return sum(((-1)**(r-1-b)*comb(r-1,b) if weighted else scale)*b**h
                       for b in (range(r) if not indices else indices[:1]))
        return 0
    peaks=[0]*(r+4)
    for x,y,z in product(range(-1,r),repeat=3):
        def terms(i):
            # degree, exponent of node b, sign
            return [(0,0,1)] if i==-1 else [(1,0,1),(0,1,-1)]
        out=[(h,r+1-h,1) for h in range(r+2)] if z==-1 else [(0,0,1)]
        ids=[i for i in (x,y,z) if i!=-1]
        coeff=defaultdict(int)
        for a,b,c in product(terms(x),terms(y),out):
            coeff[a[0]+b[0]+c[0]]+=a[2]*b[2]*c[2]*moment(ids,a[1]+b[1]+c[1],z==-1)
        target=(x==y==z==-1 or (len(ids)==3 and
                ((x+y+z)%r==0 if cyclic else x==y==z)))
        if coeff[2]!=scale*target or any(coeff[h] for h in range(3,r+2)):
            raise AssertionError((r,cyclic,x,y,z,dict(coeff)))
        for h,v in coeff.items():
            peaks[h]=max(peaks[h],abs(v))
        for q in (2*r,2*r+1,3*r):
            t=2**((q+r-1)//r)
            Q=2**q
            u=sum(v*t**h for h,v in coeff.items())
            low=coeff[0]+t*coeff[1]
            high=u-low-t*t*scale*target
            multiplier=2 if r==2 else 1
            if Q*u*multiplier%(t*t) or high*multiplier%(Q*t*t):
                raise AssertionError((q,r,cyclic,x,y,z))
    if not peaks[-1] or not peaks[1]:
        raise AssertionError(peaks)
    return (r+1)**3

if __name__=='__main__':
    total=sum(verify(r,c) for r in range(2,17) for c in (True,False))
    print(f'PASS: 30 polynomial tensors, {total} entries, {3*total} grid tests')

def xor_example(q):
    # Direct seven-term evaluation in the original XOR basis, without
    # dividing rationals. 8*6! clears the Walsh and interpolation weights.
    r=7
    Q=2**q
    t=2**((q+7+6)//7)
    den=128*t*t
    if Q%den:
        raise ValueError('insufficient precision for this test')
    def sign(i,x):
        return (-1)**((i&x).bit_count())
    def value(x,y,z,u):
        return sum(((u-b)*sign(b+4,x)+1)*((u-b)*sign(b+4,y)+1)*
                   (720*sign(b+4,z)+(-1)**(b+3)*comb(6,b+3)*
                    sum(u**h*b**(8-h) for h in range(9))) for b in range(-3,4))
    def derivative(x,y,z):
        ans=0
        for b in range(-3,4):
            a,c,d=(sign(b+4,i) for i in (x,y,z))
            w=(-1)**(b+3)*comb(6,b+3)
            ans+=(a+c-2*b*a*c)*(720*d+w*b**8)+(1-b*a)*(1-b*c)*w*b**7
        return ans
    Bmax=E2=0
    for x,y,z in product(range(8),repeat=3):
        a=value(x,y,z,t)
        e=value(x,y,z,0)+t*derivative(x,y,z)
        b,rem=divmod(a-e-den*45*int(x^y==z),Q*den)
        if rem or Q*a%den:
            raise AssertionError((q,x,y,z))
        Bmax=max(Bmax,abs(b))
        E2+=e*e
    from fractions import Fraction
    return Bmax,Fraction(E2,(den*45*8)**2)

if __name__=='__main__':
    for q in range(105,112):
        h,e2=xor_example(q)
        print(f'45 XOR: q={q}, H={h}, epsilon^2={e2}')
