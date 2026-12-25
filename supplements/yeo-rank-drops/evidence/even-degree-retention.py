"""Pure stdlib. Certify the three strict anglar/orbit comparisons; no float."""
from fractions import Fraction as F
def loglow(x):
 y=F(x-1,x+1)
 return 2*sum(y**(2*k+1)/(2*k+1) for k in range(80))
# log49 = 5 log2 + log(49/32). Positive atanh series.
l2=loglow(2)
l49=5*l2+loglow(F(49,32))
for w,m,l in [(57,13,30),(57,14,32),(58,13,32)]:
 B = w-4*F(1323645,100000)-F(4591,10000)*l49
 hi=F(2074,1000)*m+2*B-2*F(116,100)*l2
 assert hi<l
 rounded_up=(hi.numerator*10000+hi.denominator-1)//hi.denominator
 print(f'w={w}, m={m}: V <= {rounded_up}/10000 < {l}')
