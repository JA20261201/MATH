"""Independent rational/quadtree verifier of trace-centered H=5 at R=79."""
from fractions import Fraction as F
from math import isqrt, floor
from collections import deque
from row_split_audit import ru, prev_bound, rectangle_upper
from functools import cache
@cache
def rd(a):
    a=F(a); assert a>=0
    K=1<<30
    m=isqrt((a.numerator*K*K)//a.denominator)
    lo=F(m,K); assert lo**2<=a<(lo+F(1,K))**2
    return lo

def translated_box(D,r,vl,vh,wl,wh,target):
    # Use full real box and integral trace; bound L,J before tangent.
    t=r-1;k=D-vl;m=k-wl;J=k-F(9,25)*wl
    if m<=0:return True
    if J<=0:return False
    Jhi=ru(J)
    upperPref=16*vh*(16+vh+wh)
    bot=ru((vh+wh)*wh)
    # Check zero and positive and negative integers independently, by absolute value.
    possible=range(-floor(m),floor(m)+1)
    for tau in possible:
        N=16*t+m+8*tau
        Z=t+m-2*tau
        if N<0 or Z<0: continue
        Llo=rd(N)
        if Llo<=2*Jhi: return False
        # No presumption that tangent upper is monotone in L,J.
        # Fixed exact L=sqrt(N), J as box enclosures.
        # L√J ≤ rootceil(NJ); 8√J/(L−2√J) upper by denominator lower.
        cap=ru(N*J)+8*Jhi/(Llo-2*Jhi)+F(4,5)*ru(wh*Z)+bot
        if upperPref*(cap**2*m/t**3)**t>=target:return False
    return True

def refine(D,r,target):
    Q=deque([(F(0),F(D),F(0),F(D),0)])
    nodes=internal=traceleaf=rowleaf=depth=0
    while Q:
        vl,vh,wl,wh,d=Q.popleft();nodes+=1;depth=max(depth,d)
        if rectangle_upper(D,r,vl,vh,wl,wh)<target: rowleaf+=1;continue
        if translated_box(D,r,vl,vh,wl,wh,target): traceleaf+=1;continue
        assert d<28,(r,d,vl,vh,wl,wh)
        vm=(vl+vh)/2;wm=(wl+wh)/2
        for a,b in ((vl,vm),(vm,vh)):
            for c,e in ((wl,wm),(wm,wh)):
                Q.append((a,b,c,e,d+1))
        internal+=1
    assert nodes==4*internal+1 and rowleaf+traceleaf==3*internal+1
    return nodes,rowleaf,traceleaf,internal,depth
def main(H=5,R=79):
    D=R-16;target=1<<(64*H)
    ranks=[r for r in range(1,5*R) if prev_bound(R,r)>=target]
    print('prior cap survivors:',len(ranks),min(ranks),max(ranks),flush=True)
    results=[]
    for r in ranks:
        results.append(refine(D,r,target))
        print(r,*results[-1],flush=True)
    sums=[sum(x[i] for x in results) for i in range(4)]
    print('Quadtree:',len(results),'roots;',sums,'nodes/row leaves/translated leaves/internal; max depth',max(x[4] for x in results))
    assert sum(x[0]-4*x[3] for x in results)==len(results)
    assert sum(x[1]+x[2]-3*x[3] for x in results)==len(results)
    print("PASS all",5*R-1,"integer ranks; continuous rectangle and every admissible integer trace covered.")
if __name__=="__main__":
    import sys
    main(*map(int,sys.argv[1:]))
