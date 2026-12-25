"""Exact bounds for the strongly connected z=c=6, g=a=4, w=55 packet exclusion.
Run with four-kernel-gram.py on PYTHONPATH, or pass its path as sys.argv[1].
"""
from fractions import Fraction as F
from pathlib import Path
import runpy, sys
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("four-kernel-gram.py")
m=runpy.run_path(str(p)); W, P, fp, logs, val = [m[k] for k in ('W','FACT','fp','logs','val')]
def lower(x):return x-1-sum(F(w,10**6)*logs(abs(val(poly,x)))[1] for poly,w in zip(P,W))
B=55-4*lower(F(16))-F(W[0],10**6)*logs(F(49))[0]
assert B<F(128,1000)
assert fp(F(16))>F(959,1000)
assert B/fp(F(16))<F(134,1000)
lam=F(6,5); assert lower(lam)>B and fp(lam)>0
d,y=F(3,8),F(9,8)
assert F(134,1000)<d*d
assert lam*(1+F(134,1000)/(16-lam))<y*y
assert (2+d)**2+y*y<7
assert F(87,100)**2>F(3,4)
for threshold, n in [(F(53,100),1),(F(81,100),2)]:
    assert (4*threshold+d*F(87,100))**2+y*y*F(3,4)<7*n
    assert -4*threshold**2+d/2+y*(1-threshold**2)<(0 if n==1 else -2)
print("PASS: w55, g=a=4, z=c=6 packet incompatible with strong connectivity")
