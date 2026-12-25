"""Quarter-grid, any-reserve necessary surplus gap at a semisimple five-null SCC."""
from fractions import Fraction as F
from functools import cache
def Q(x):return F(str(x))
@cache
def ln(n):
    # Lower ln of integer n>=1; range-reduce to [1,2), use positive atanh terms.
    k=n.bit_length()-1
    def series(u):return 2*sum(u**(2*i+1)/(2*i+1) for i in range(12))
    return k*series(F(1,3))+series(F(n-(1<<k),n+(1<<k)))
mid=(Q("13.144298219"),Q(".579930"),Q(".604"))
new=(Q("13.14596943"),Q(".562"),Q(".730"))
def slack(w,P,al,row):
    t,a,c=row
    return w-5*t-a*ln(P)-2*c*al*ln(2)
def run(theta,al):
    # theta is an UPPER bound on V-2m-(x-2), al a LOWER bound on alpha.
    top=(148+theta)//2
    assert top<=75 and slack(75,4**12,0,mid)<0
    # c<=z<=w from no zero column and n<=||A||². L<=11 by preceding line.
    rows=[]
    for w in range(top+1):
     for c in range(w+1):
      for L in range(max(0,2*w-138-theta),12):
       P=(c+1)**2*4**L
       if min(slack(w,P,al,q) for q in (mid,new))<0:continue
       for j in range(1,L+c-5+1):
        if 2*w>148+theta-2*max(c-j,0) or L<10-2*c+j:continue
        rows.append((w,c,j,L))
    return rows
assert run(2,2)==[(70,6,1,0)]
assert run(-1,1)==[]
assert run(-2,0)==[(68,6,1,0)]
assert slack(70,49,2,new)<Q('.060') and slack(70,55,2,new)<0
assert slack(68,49,0,mid)<Q('.022') and slack(68,51,0,mid)<0
print('PASS V>=2, V=1, V=0 relaxed scalar rows:',run(2,2),run(-1,1),run(-2,0))
print('PASS seven-column budgets: .060 and .022; positive Gram products below 55 and 51')
