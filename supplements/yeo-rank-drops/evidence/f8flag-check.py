from fractions import Fraction as Q
from math import isqrt
def sup(q):
    scale=10**9
    x=isqrt(q.numerator*scale**2//q.denominator)
    return Q(x+(x*x*q.denominator<q.numerator*scale**2),scale)
for R,H,s in [(61,4,4),(62,4,4),(63,4,4),(46,3,5),(47,3,5)]:
    maxima=(0,0)
    for rank in range(1,R+2*s-13):
        vol=Q(R*(R-16))
        if rank>=2: vol*=(4*sup(Q(R-16,rank-1))+sup(Q(R*(R-16)))/(rank-1))**(2*(rank-1))
        X=Q(R,rank)**rank
        if 16*rank>R: X=16*Q(R-16,rank-1)**(rank-1)
        assert vol*X<2**(64*H)
        maxima=max(maxima,(vol*X,rank))
    b,ix=maxima; bits=(b.numerator//b.denominator).bit_length();print(R,H,s,rank,ix,bits,64*H)
