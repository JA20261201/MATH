"""Independent inverted linear envelope: enumerate (j,L,c) first, both endpoints for w.
Conservative log estimate from floor(log2(N)*512) computed by integer bit length.
"""
from fractions import Fraction as Q
from functools import cache
from math import ceil
log2lo=Q(693147,10**6)
assert 2*sum(Q(1,(2*i+1)*3**(2*i+1)) for i in range(8))>log2lo
@cache
def llo(n):
 return ((n**512).bit_length()-1)*log2lo/512
facets=[(Q('13.144298219'),Q('.579930'),Q('.604')),(Q('13.14596943'),Q('.562'),Q('.730'))]
for theta,al in [(2,2),(-1,1),(-2,0)]:
 got=[]
 for L in range(12):
  for c in range(76):
   P=(c+1)**2*4**L
   wlo=max(c,*[ceil(5*F+a*llo(P)+2*e*al*log2lo) for F,a,e in facets])
   jmax=min(L+c-5,L+2*c-10)
   for j in range(1,jmax+1):
    whi=min((148+theta)//2-max(0,c-j),(L+138+theta)//2)
    for w in range(wlo,whi+1):got.append((w,c,j,L))
 print(theta,al,got)
 assert got==({2:[(70,6,1,0)],-1:[],-2:[(68,6,1,0)]}[theta])
F,a,e=facets[0]; assert 5*F+a*llo(4**12)>75
# Maintain a separate log bound at higher resolution for tiny endpoint slack tests.
def strongllo(n):return ((n**(2**15)).bit_length()-1)*log2lo/(2**15)
for w,k,al,idx,margin in [(70,55,2,1,Q('.060')),(68,51,0,0,Q('.022'))]:
 F,a,e=facets[idx]
 assert w-5*F-a*strongllo(49)-2*e*al*log2lo<margin
 assert w-5*F-a*strongllo(k)-2*e*al*log2lo<0
# A simpler residual-val-zero norm-angle test: exp(.022/.60)<1.04
z=Q(104,100)
assert Q(60,100)*(2*(z-1)/(z+1))>Q(22,1000)
delta,beta=Q(153,1000),Q(1022,1000)
assert Q(22,1000)/Q(95,100)<delta**2
assert beta**2>z*(1+delta**2/(16-z))
assert 3*(7-delta**2-beta**2-3*beta)>(5*delta/2)**2
print("independent exact endpoints and uncharged V=0 norm-angle pass")
