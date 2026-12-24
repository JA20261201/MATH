from fractions import Fraction as F
ln2=2*sum(F(1,3)**(2*k+1)/F(2*k+1) for k in range(5))
assert ln2>F(69314,100000)
l=F(69314,100000)
assert 194**9<9**9*2**40
assert F(85,2)*(F(184,125)-2*l)<F(33,25)*4*l
assert F(380,9)<F(85,2)
assert 80*(F(357,250)-2*l)<F(1211,1000)*4*l
assert 72*F(10,9)<=80
assert 40*(F(357,250)-2*l)<2*F(1211,1000)*l
print('Exact bounded-orbit degree38, degree72 and degree/valuation comparisons: PASS')
