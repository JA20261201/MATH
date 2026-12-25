"""Independent rational/quadtree audit: defective H=5 at R=78 only."""
from fractions import Fraction as F
from math import isqrt
from functools import cache
from collections import deque
@cache
def ru(a):
    # Rational upper square root using integer comparison at 2^30 precision.
    a=F(a)
    assert a>=0
    K=1<<30
    m=isqrt((a.numerator*K*K)//a.denominator)
    hi=F(m+1,K)
    assert F(m,K)**2<=a<hi**2
    return hi
def prev_bound(R,r):
    D=R-16;n=r-1
    if r==1: return R*R*D
    top=4*ru(F(D,n))+ru(R*D)/n
    if R>=16*r:
        return R*D*(top**2)**n*F(R,r)**r
    p=2*n
    def peak(j):
        return F(j,p+j)**j*F(p,p+j)**p
    return (top**2*F(D,n))**n*16*D*(16*peak(1)+D*peak(2))
def rectangle_upper(D,r,vl,vh,wl,wh):
    k=D-vl
    if k<=wl: return F(0)
    z=4*ru(r*k)+k+ru(vh*wh)
    n=r-1
    return 16*vh*(16+vh+wh)*(z*z*(k-wl)/n**3)**n
def refine(D,r,target):
    # Four-way rectangle bisection, different from source's longest-side binary splits.
    nodes=0;leaf=0;internal=0;depth=0
    todo=deque([(F(0),F(D),F(0),F(D),0)])
    while todo:
        vl,vh,wl,wh,d=todo.popleft();nodes+=1;depth=max(depth,d)
        if rectangle_upper(D,r,vl,vh,wl,wh)<target: leaf+=1;continue
        assert d<30,(r,d,vl,vh,wl,wh)
        vm=(vl+vh)/2;wm=(wl+wh)/2
        for a,b in ((vl,vm),(vm,vh)):
            for c,e in ((wl,wm),(wm,wh)):
                todo.append((a,b,c,e,d+1))
        internal+=1
    assert nodes==4*internal+1 and leaf==3*internal+1
    return nodes,leaf,internal,depth
def main():
    R=78;D=R-16;target=1<<320
    survivors=[r for r in range(1,5*R) if prev_bound(R,r)>=target]
    print('prior cap survivors:',survivors)
    results=[refine(D,r,target) for r in survivors]
    totals=[sum(x[i] for x in results) for i in range(3)]
    print('Quadtree:',len(results),'roots;',totals,'nodes/leaves/internal; max depth',max(x[3] for x in results))
    assert sum(x[0]-4*x[2] for x in results)==len(results)
    assert sum(x[1]-3*x[2] for x in results)==len(results)
    print('PASS all 389 integer ranks; continuous rectangle covered by closed rational leaves.')
if __name__=='__main__': main()
