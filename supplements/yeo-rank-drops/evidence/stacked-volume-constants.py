"""Exact rational certificates for the written q>=38 stacked-volume proof."""
from fractions import Fraction as F
from math import factorial

def exp_lower(x, n=12):
    return sum(x**k/factorial(k) for k in range(n+1))

x=F(1,3)
ln2_lower=2*sum(x**(2*k+1)/F(2*k+1) for k in range(9))
ln2_upper=ln2_lower+2*x**19/(19*(1-x*x))
assert F(6931,10000)<ln2_lower<ln2_upper<F(694,1000)
assert F(282572,100000)**3>F(361,16)
assert exp_lower(F(16,15))>F(290567,100000)
B1=F(1,10)+F(3,2)*F(282572,290567)
assert B1<F(1558728,1000000)
assert F(2081,1000)**4>F(75,4)
assert exp_lower(F(21,20))>F(285765,100000)
B2=F(1,10)+2*F(2081,1000)/F(285765,100000)
assert B2<F(1557,1000)
assert F(2803,1000)**3>22
assert exp_lower(F(34,33))>F(2801,1000)
B3=F(1,22)+F(3,2)*F(2803,2801)
assert B3<F(1547,1000)
assert max(B1,B2,B3)<36*ln2_lower/16
# Bound e by summing through degree 12 plus a geometric remainder.
assert exp_lower(F(1))+F(1,factorial(13))/(1-F(1,14))<F(2719,1000)
assert 8*F(2719,1000)/19<F(1145,1000)
assert -1-F(8,25)+F(1145,1000)<0
assert -2+F(5,13)<-F(8,5)
assert F(1415,1000)**2>2 and 24<25
assert exp_lower(F(169,100))>4+F(1415,1000)
assert (F(169,100)+F(3,2)*F(694,1000))/2<F(1375,1000)
assert F(7,2)*ln2_lower>2
print("Stacked-volume rational constants: PASS (q>=38, all k)")
print("B1 <", B1, "; B2 <", B2, "; B3 <", B3)
