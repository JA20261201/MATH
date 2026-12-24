"""Exact rational certificates for the filtered stacked-volume refinement."""
from fractions import Fraction as F
from math import factorial

def exp_lower(x):
    return sum(x**k/factorial(k) for k in range(13))

x=F(1,3)
ln2lo=2*sum(x**(2*k+1)/F(2*k+1) for k in range(9))
ln2hi=ln2lo+2*x**19/(19*(1-x*x))
eulerhi=F(2719,1000)
assert exp_lower(F(1))+F(1,factorial(13))/(1-F(1,14))<eulerhi
assert F(69314,100000)<2*sum(x**(2*k+1)/F(2*k+1) for k in range(5))
assert F(69314,100000)<ln2lo<ln2hi<F(694,1000)
assert F(1415,1000)**2>2

for d,b,j,eta,delta,cut,rows,logup,bound in [
    (8,3,3,F(31,1000),F(954,1000),205,
      [(2929977,2794848),(2338897,2728437),(2926690,2730982)],F(225,100),F(2152648,1000000)),
    (16,4,4,F(13,1000),F(1),1055,
      [(3073501,2750450),(2546990,2719941),(3070666,2720273)],F(286,100),F(2823852,1000000))
]:
    L=1+d*(1-delta);d0=d*d+d
    assert 1-(d+1)*eta>0
    assert 1+d+1-2*(d+1)*eta>0
    assert d0*d0>8*(d0+2*(d+1))
    assert eulerhi*d*d<j*(1-eta)*d0
    assert d0-2*(d-1)>0
    assert (b+F(j+2,2))*ln2lo>F(j+3,2)
    assert exp_lower(logup)>d+F(1415,1000)
    fallback=(logup+F(j+2,2)*F(694,1000))/2
    c=F(1,2*(d+1)); L3=d0+L;c3=L/(2*L3)
    cases=[(F((d+1)**2)*(1-eta)**j,j+1,c),
           (delta*L3,j+2,c3),
           (L3,j+1,c3)]
    bounds=[]
    for (li,mi,ci),(a,beta) in zip(cases,rows):
        a=F(a,1000000);beta=F(beta,1000000)
        assert a**mi>li
        assert exp_lower(1+2*ci/mi)>beta
        bounds.append(ci+F(mi,2)*a/beta)
    assert max(bounds+[fallback])<bound
    assert bound<(cut-(j-1)*b)*F(69314,100000)/(d*d)
    print(f'd={d}, q>={cut}: PASS; all log-volume bounds < {bound}')
