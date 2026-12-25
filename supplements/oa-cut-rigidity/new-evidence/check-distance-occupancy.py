from itertools import combinations,product
from math import comb
from fractions import Fraction
def cuts(k):
 return [sum(1<<i for i in a) for a in combinations(range(2*k),k)]
def run(k,C,s):
 fs=(1<<(2*k))-1; sets=cuts(k); M=len(sets)
 mx=0
 for x in range(fs+1):
  if x in C: continue
  B=[fs^(x^w) for w in C]
  N=sum(any((I&b)==I for b in B) and any(((fs^I)&b)==fs^I for b in B) for I in sets)
  mx=max(mx,N)
  h=s*s//4
  assert N*(2*k*k-h)<=M*k*k
  if s<=k-3: assert N*(k*k+k-h)<=M*k
  if 2*s<k: assert N<=2*comb(s,s//2)
 return mx,M
for k in range(2,6):
 for s in range(k-1):
  C=[0,(1<<(2*k-s))-1]; N,M=run(k,C,s)
  assert N==2*comb(s,s//2)
  print(k,s,N,M)
