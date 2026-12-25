"""Exact all-nullity defective branch R=78 at d=4, q=32.
Integer branch-and-bound; no third-party packages. Companion prior single-root
certificate needed for the small (and noncritical) ranks; no AST/network access.
"""
from math import isqrt
import importlib.util as ilu
from pathlib import Path
name=Path(__file__).with_name('directional-one-root-audit.py')
spec=ilu.spec_from_file_location('olddirectional',name)
module=ilu.module_from_spec(spec);spec.loader.exec_module(module)
Q=1<<20; H=5; R=78; D=R-16; E=1<<(64*H)
ceilroot=lambda n: (lambda m: m+int(m*m<n))(isqrt(n))
def run(r):
    n=r-1
    denom=(E*Q**2)*(Q**3*n**3)**n
    stack=[(0,D*Q,0,D*Q)]
    nodes=dead=closed=split=0
    while stack:
        vl,vh,wl,wh=stack.pop()
        nodes+=1
        if vl+wl>=D*Q:
            dead+=1;continue
        k=D*Q-vl
        A=4*ceilroot(r*k*Q)+k+ceilroot(vh*wh)
        P=16*vh*(16*Q+vh+wh)
        if P*(A*A*(k-wl))**n <denom:
            closed+=1;continue
        if vh-vl>=wh-wl:
            m=(vl+vh)//2
            if m==vl: raise ArithmeticError((r,vl,vh,wl,wh))
            stack.extend(((vl,m,wl,wh),(m,vh,wl,wh)))
        else:
            m=(wl+wh)//2
            if m==wl: raise ArithmeticError((r,vl,vh,wl,wh))
            stack.extend(((vl,vh,wl,m),(vl,vh,m,wh)))
        split+=1
    assert nodes==2*split+1 and (dead+closed)==split+1
    return (nodes,dead,closed,split)
if __name__=='__main__':
    cases={}; old=0
    for r in range(1,5*R):
        if module.interval(R,r)[1]<E:
            old+=1;continue
        assert R<16*r and r>1
        cases[r]=run(r)
    print('Old-cap closed:',old,'ranks. Refined ranges:',min(cases),max(cases),len(cases))
    print('Totals (nodes, energy-empty/endpoint, upper-certified, split):',tuple(map(sum,zip(*cases.values()))))
    print('All rank values 1 through',5*R-1,'closed. For rank >=',5*R,'unfiltered cap <1.')
    for r in sorted(cases): print(r,*cases[r])
