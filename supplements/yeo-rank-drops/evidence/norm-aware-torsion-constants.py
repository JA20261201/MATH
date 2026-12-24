from fractions import Fraction as F
def logm(t):
    s=sum((2*t**(2*i+1)/(2*i+1) for i in range(16)),F(0))
    return s,s+2*t**33/(33*(1-t*t))
l2,h2=logm(F(1,3))
def logint(n):
    p=1;k=0
    while n>=2*p:p*=2;k+=1
    l,h=logm(F(n-p,n+p))
    return l+k*l2,h+k*h2
for b,q in [(2,30),(3,186),(4,1014),(5,5109),(6,24573)]:
    d=2**b
    assert q*l2+2*b*b*l2*l2>F(d*d,2)*logint(d*d+d+1)[1]
    assert d+1<4*b*b*l2*l2
assert F(29)+4*F(33,25)>34
assert F(2)+4*F(33,25)/16>F(34,16)
assert F(36)+4*F(33,25)>16*(F(34,16)+(2+8*F(33,25)/36)/6)
assert (36+4*F(1211,1000))/16>F(33,16)+(2+8*F(1211,1000)/36)/5
print('Exact norm-aware semisimple thresholds and ideal Gram/SCC comparisons: PASS')
