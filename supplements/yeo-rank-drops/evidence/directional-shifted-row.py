"""Trace-centered defective flag, d=4 q=32; exact rational-outward interval proof."""
from math import isqrt
from pathlib import Path
import importlib.util as I
def loadfile(name):
    s=I.spec_from_file_location('_dep',Path(__file__).with_name(name))
    m=I.module_from_spec(s);s.loader.exec_module(m);return m
dep=loadfile('directional-one-root-audit.py')
Q=1<<18
def rt(n):
    m=isqrt(n);return m+int(m*m<n)
def ceildiv(n,d):
    return -(-n//d)

def close_rank(H,R,r):
    t=r-1; D=R-16
    denom=((1<<(64*H))*Q**2)*(Q**3*t**3)**t
    op=[(0,D*Q,0,D*Q)]
    old=new=split=dead=0
    while op:
        vl,vh,wl,wh=op.pop(); K=D*Q-vl; M=K-wl
        if M<=0: dead+=1;continue
        P=16*vh*(16*Q+vh+wh)
        test=lambda cap: P*(cap**2*M)**t<denom
        if test(4*rt(r*K*Q)+K+rt(vh*wh)): old+=1;continue
        J=ceildiv(25*K-9*wl,25)
        c=rt(J*Q); bot=rt(wh*(vh+wh)); ran=M//Q
        for tau in range(ran,-ran-1,-1):
            N=16*t*Q+M+8*tau*Q
            if N<=0: break  # abandon THIS sufficient test; subdivision follows
            d=isqrt(N*Q)-2*c
            if d<=0: break
            Z=M+(t-2*tau)*Q
            if Z<0: continue  # ||P'X-I||_F^2 cannot be negative
            cap=rt(N*J)+ceildiv(8*Q*c,d)+ceildiv(4*rt(wh*Z),5)+bot
            if not test(cap): break
        else:
            new+=1;continue
        if vh-vl>=wh-wl:
            x=(vl+vh)//2; assert x>vl,(r,vl,vh,wl,wh)
            op.extend(((vl,x,wl,wh),(x,vh,wl,wh)))
        else:
            x=(wl+wh)//2; assert x>wl,(r,vl,vh,wl,wh)
            op.extend(((vl,vh,wl,x),(vl,vh,x,wh)))
        split+=1
    assert old+new+dead==split+1
    return old,new,split,dead

def run(H,R):
    target=1<<(64*H); checks={}
    for r in range(1,5*R):
        if dep.interval(R,r)[1]<target: continue
        assert r>1 and R<16*r
        checks[r]=close_rank(H,R,r)
    sums=tuple(map(sum,zip(*checks.values()))) if checks else (0,0,0,0)
    assert sums[0]+sums[1]+sums[3]==len(checks)+sums[2]
    print('H R prior-closed remaining-ranks old-flagleaves trace-flagleaves splits energyempty',H,R,5*R-1-len(checks),(min(checks),max(checks),len(checks)) if checks else (),*sums,flush=True)
    return checks
if __name__=='__main__':
    import sys
    if len(sys.argv)>1:
        run(int(sys.argv[1]),int(sys.argv[2]))
    else:
        run(5,79)
