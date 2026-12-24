from fractions import Fraction as F
from math import factorial
# q>=40, d=4, eta=3/4, j=3: rigorous upper bounds on B1 and B2.
assert F(2803,1000)**3>22
assert sum((1+F(1,33))**k/factorial(k) for k in range(9))> F(2801,1000)
assert F(2081,1000)**4>F(75,4)
assert sum(F(21,20)**k/factorial(k) for k in range(9))>F(2857,1000)
b1=F(1,22)+F(3,2)*F(2803,2801)
b2=F(1,10)+2*F(2081,2857)
assert b1<F(1547,1000) and b2<F(1557,1000)
z=F(1,3)
ln2lo=2*sum(z**(2*k+1)/F(2*k+1) for k in range(9))
assert ln2lo>F(6931,10000)
assert 16*max(b1,b2)<36*ln2lo
print('adaptive bounds <',F(1547,1000),F(1557,1000),'strict q40 saturation')
# Two-log auxiliary function minima and normal SCC scalar step.
assert 2*(F(7,13)+F(7,13)**3/3)>F(7,6)
assert 2*F(3,17)>F(1,3)
assert sum(F(9,10)**k/factorial(k) for k in range(5))>F(7,3)
assert sum(F(3,10)**k/factorial(k) for k in range(5))>F(4,3)
assert F(3,10)+F(7,10)*F(7,6)+F(14,15)*F(1,3)>F(7,5)
assert F(7,3)-F(7,10)*F(9,10)-F(14,15)*F(3,10)>F(7,5)
assert F(6,5)**2>F(7,5) and 4*F(6,5)+F(7,5)==F(31,5)
assert 31**90<5**90*4**119
print('two-log and normal SCC scalar inequalities pass')
# Exactly certified additional all-k sufficient thresholds:
# (d,b,j,eta,root1up,exp1lo,root2up,exp2lo,qcut).
for d,b,j,eta,root1,exp1,root2,exp2,qcut in [
    (8,3,4,F(86,100),F(29342,10000),F(27377,10000),F(23367,10000),F(27793,10000),209),
    (16,4,5,F(97,100),F(30718,10000),F(27212,10000),F(25583,10000),F(27450,10000),1060),
]:
    g=1+d*(1-eta);L1=d*d+d+g;c1=g/(2*L1)
    L2=(d+1)**2*eta;c2=F(1,2*(d+1))
    assert root1**j>L1 and root2**(j+1)>L2
    assert sum((1+2*c1/j)**k/factorial(k) for k in range(11))>exp1
    assert sum((1+2*c2/(j+1))**k/factorial(k) for k in range(11))>exp2
    B1=c1+F(j,2)*root1/exp1;B2=c2+F(j+1,2)*root2/exp2
    assert d*d*max(B1,B2)<(qcut-(j-1)*b)*ln2lo
    print('uniform d',d,'q>=',qcut,'certified')
# Left-multiplier sharper q39 d4 split. Every transcendental comparison uses rational bounds.
def Sexp(x):return sum(x**k/factorial(k) for k in range(21))
B=F(16028,10000)
assert Sexp(F(16,5)) > (5*F(993,1000))**2*(F(3,2)/(B-F(1,10)))**3
assert Sexp(F(21,5)) > 25*F(85,100)*(2/(B-F(1,10)))**4
assert Sexp(F(767,250)) > F(4935,1000)**2*(F(3,2)/(F(16,10)-F(35,1000)))**3
eta=F(7,1000);v=(1-eta)*(20+F(8,5)-5*eta)
sl,su=F(46275,10000),F(46276,10000)
tl,tu=F(8366,100000),F(8367,100000)
assert sl**2<v<su**2 and tl**2<eta<tu**2
Fl=(1-eta)*(sl+4*tl+eta);Fu=(1-eta)*(su+4*tu+eta)
assert Fu<F(4935,1000)
dlo=(1-eta)*((1-eta)*(F(8,5)-5*eta)/(2*su)+eta/2)
dhi=(1-eta)*((1-eta)*(F(8,5)-5*eta)/(2*sl)+eta/2)
assert F(34,1000)<dlo/Fu<dhi/Fl<F(35,1000)
assert 37*ln2lo/16>B
assert F(1415,1000)**2>2
assert Sexp(F(11,4)) > (4+F(1415,1000))*2*F(1415,1000)
print('left-multiplier adaptive q>=39 certificate PASS')
