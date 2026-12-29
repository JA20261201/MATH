#!/usr/bin/env python3
"""Exact maximal-minor/log-free checks; no numerical linear algebra. Python 3."""
from itertools import product, combinations
from collections import Counter
from functools import reduce
from math import gcd
from argparse import ArgumentParser


def det3(a):
    x,y,z,u,v,w,l,m,n=a
    return x*(v*n-w*m)-y*(u*n-w*l)+z*(u*m-v*l)


def minor3_stats(a):
    det=det3(a)
    if det:
        return 3,abs(det),det*det
    g=ss=0
    for i,j in ((0,1),(0,2),(1,2)):
        for k,l in ((0,1),(0,2),(1,2)):
            m=a[3*i+k]*a[3*j+l]-a[3*i+l]*a[3*j+k]
            g=gcd(g,m); ss+=m*m
    if g:
        return 2,g,ss
    g=reduce(gcd,a,0)
    return (1,g,sum(x*x for x in a)) if g else (0,1,1)


def zero_mult3(a):
    x,y,z,u,v,w,l,m,n=a
    if det3(a): return 0
    if x*v+x*n+v*n-y*u-z*l-w*m: return 1
    return 2 if x+v+n else 3


def inspect(a,d,n,rank_a,nu,r,t,ss):
    s=n-r; rtotal=sum(x*x for x in a)-s*d*d
    k=r-nu; k1=n-rank_a; defect=nu-k1; surplus=rtotal-k
    assert k>=0 and defect>=0 and surplus>=0
    assert surplus!=0 or defect==0
    # v^2=sum of the squares of rank-r minors, including empty minor 1.
    assert ss%(t*t)==0
    j2=ss//(t*t)
    lhs=ss*d**(2*surplus)
    rhs=d**(2*nu)*(d+1)**(2*rtotal)
    assert lhs<=rhs and (surplus==0 or lhs<rhs)
    eligible=j2*d**(2*surplus)>=d**(2*defect)
    assert eligible or defect>=2
    if eligible:
        target=d**k1*(d+1)**rtotal
        assert t<=target
        eqclass=all(x in (-d,0,1) if i//n==i%n else x==0 for i,x in enumerate(a))
        assert (t==target)==eqclass
    return defect,surplus,eligible,j2


def projector_den3(a,r):
    if r in (0,3):
        return 1
    rows=[a[i:i+3] for i in (0,3,6)]
    if r==1:
        u=next(row for row in rows if any(row))
    else:
        for x,y in combinations(rows,2):
            u=(x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
            if any(u):break
    g=reduce(gcd,u,0)
    return sum((x//g)**2 for x in u)


def sweep(d,alphabet):
    obs=Counter()
    for a in product(alphabet,repeat=9):
        b=tuple(x+d*(i%4==0) for i,x in enumerate(a))
        ra=minor3_stats(a)[0]; nu=zero_mult3(a)
        r,t,ss=minor3_stats(b)
        delta,gap,ok,j2=inspect(a,d,3,ra,nu,r,t,ss)
        obs['matrices']+=1; obs['defect1']+=delta==1
        obs['defect>=2']+=delta>=2
        obs['noncoordinate_defect1']+=(delta==1 and j2>1)
        lr=projector_den3(b,r)
        ll=projector_den3(tuple(b[3*(i%3)+i//3] for i in range(9)),r)
        for l in (lr,ll):
            e=min(d%l,(-d)%l)
            assert gap-delta>=-(3-r)*max(0,e*e-1)
        obs['congruence_noncoordinate']+=int(lr>1 and ll>1 and
                                              (min(d%lr,(-d)%lr)<=1 or min(d%ll,(-d)%ll)<=1))
        obs['rank_budget_fails']+=gap<delta
        obs['height_test_fails']+=not ok
    return dict(sorted(obs.items()))


def det(a):
    if not a:return 1
    if len(a)==1:return a[0][0]
    return sum((1 if j%2==0 else -1)*x*det([r[:j]+r[j+1:] for r in a[1:]]) for j,x in enumerate(a[0]))


def minors(a,r):
    n=len(a)
    return [det([[a[i][j] for j in js] for i in is_]) for is_ in combinations(range(n),r) for js in combinations(range(n),r)]


def stats(a):
    for r in range(len(a),-1,-1):
        ms=minors(a,r)
        if any(ms):return r,reduce(gcd,ms,0),sum(x*x for x in ms)


def block_examples():
    for d in range(4,22,2):
        h=d//2
        a=[[-h,-h,0,0],[-h,-h,0,0],[0,0,0,1],[0,0,0,0]]
        b=[[x+d*(i==j) for j,x in enumerate(row)] for i,row in enumerate(a)]
        # char(A)=t^3(t+d) from the two blocks.
        ra=stats(a)[0]
        r,t,ss=stats(b)
        assert t==d**3//2
        assert inspect(sum(a,[]),d,4,ra,3,r,t,ss)==(1,1,True,4)
    for d in (3,4,5,6):
        for q in (2,3,4):
            n=q+2; e=d%2; h=(d-e)//2
            a=[[0]*n for _ in range(n)]
            a[0][0]=a[1][1]=-h-e
            a[0][1]=a[1][0]=-h
            a[0][2]=1; a[1][2]=-1
            for i in range(2,n-1):a[i][i+1]=1
            c=[[x+d*(i==j) for j,x in enumerate(row)] for i,row in enumerate(a)]
            ra=stats(a)[0]
            r,t,ss=stats(c)
            nu=q+1-e  # block triangular; polynomial (x+d)(x+e)x^q
            de,su,ok,j2=inspect(sum(a,[]),d,n,ra,nu,r,t,ss)
            assert j2==4 and de==q-e and su>=de and ok
    print("9 direct-sum and 12 connected-pattern examples passed",flush=True)


if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('--full',action='store_true',help='include also -2 in the cube alphabet')
    args=p.parse_args(); block_examples()
    alphabet=(-2,-1,0,1) if args.full else (-1,0,1)
    for d in (2,3,4):
        print('d',d,sweep(d,alphabet),flush=True)

