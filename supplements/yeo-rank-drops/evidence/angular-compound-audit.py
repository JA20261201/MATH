"""Exact constants for the bounded-slope transfer of two Gram auxiliaries."""
from fractions import Fraction as Q
def ten(x): return Q(str(x))
cs=list(map(ten,['.579930','.031700','.030985','.013106','.001236']))
fprime=1-sum(w*a/Q(16*a+b) for w,(a,b) in zip(cs,[(1,0),(1,-1),(2,-1),(3,-2),(5,-3)]))
slope=ten('.835')
lhs=fprime-(slope+ten('.06'))/16
assert lhs>ten('.902')
v=1-ten('.68')/16-ten('.06')/15-(slope+ten('.02'))/16
assert v>ten('.900')
print("five-linear directional derivative",lhs,"> .902; two-factor",v,"> .900")
# 1/2 / log(3/2) < 1.30; first term of log via atanh .2.
assert Q(1,2)/(2*Q(1,5))<Q(13,10)
middle=cs[0]+2*cs[2]+Q(5,2)*cs[3]+4*cs[4]
far=cs[0]+cs[1]+Q(8,5)*cs[2]+2*cs[3]+3*cs[4]
assert middle<ten('.70') and far<ten('.70')
# Prove x^m >= (a*x+b)^n for x>=x0, using positive integer arithmetic.
# logarithmic derivative nonnegative when (m-n)*a*x +m*b >=0 (monotone in x).
for base,m,n,a,b in [(Q(3,2),2,1,2,-1),(Q(3,2),5,2,3,-2),(Q(3,2),4,1,5,-3),
                      (Q(2),8,5,2,-1),(Q(2),2,1,3,-2),(Q(2),3,1,5,-3)]:
    assert base**m>=(a*base+b)**n and (m-n)*a*base+m*b>=0
print("fmid≥h+.06u: middle/far log coefficients",middle,far,"< .70")
print("two-factor≥h+.02u: from .64u≥.56u plus .06 log(x/(x−1))≥0 for x>1")
