"""Exact integer row-envelope and rational Gram certificate."""
from math import isqrt
T=10;types=[];hist=[0]*4
def mk(row,en,prev):
    if en>=2:types.append((en-1,tuple(row)))
    for a in range(1,min(prev,isqrt(T+1-en))+1):
        mk(row+[a],en+a*a,a)
mk([],0,isqrt(T+1));types.sort()
def test(pats):
    rows=pats+[(1,)]*(T+1);c=[1]*len(rows)
    for k in range(1,4):
        top=sorted(c,reverse=True)
        c=[min(4*v,sum(a*y for a,y in zip(row,top))) for row,v in zip(rows,c)]
        if max(c)<4**k:
            hist[k]+=1
            return
    raise AssertionError(pats)
def rec(pats,rem,lo):
    test(pats)
    for i in range(lo,len(types)):
        cost,row=types[i]
        if cost>rem:break
        rec(pats+[row],rem-cost,i)
rec([],T,0)
assert hist==[0,98,219,1]
print('row types',len(types),'multisets',sum(hist),'elimination histogram',hist)
S=10**6;count=0
for r in range(2,32):
    for m in range(1,r):
        lo,hi=S,16*S+1
        while hi-lo>1:
            mid=(hi+lo)//2
            if mid**m<=16*S**m:lo=mid
            else:hi=mid
        assert lo**m<=16*S**m<(lo+1)**m
        a=r*S-m*lo
        if a<=0:continue
        num=256*a**(r-m)
        den=((r-m)*S)**(r-m)
        assert num<9*den
        count+=1
print('Gram bound inputs with positive residual energy',count,'all <9')
