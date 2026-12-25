"""Exact constants for the elementary step-four induction, no search."""
from fractions import Fraction
from math import comb
constant = Fraction(53,32)**4 * Fraction(9,4)**3
assert constant == Fraction(5752160649,67108864)
assert constant > Fraction(256,3)
# Verify each factor lower at its worst parameter boundaries.
assert all(12*7+11*0-21*i >= 0 for i in range(1,5))
assert all(7-3+16-5*i > 0 for i in range(1,4))
print("Growth ratio:", constant, ">", Fraction(256,3))
expected = (253968342659024,1010845917010356,414382029348091,1689201075234526)
for k,gap in zip(range(30,34),expected):
    m=k//4
    A=2**(2*k-(k//2+2))*m*(m-1)
    C=comb(2*k-m,k-m)
    assert C-A == gap > 0
    print("k",k,"m",m,"gap",gap)
print("BASE_AND_RATIO_PASS")
