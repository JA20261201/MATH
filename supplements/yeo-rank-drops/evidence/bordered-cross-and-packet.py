"""Cross-layer by all 2x2 minors; mixed nil packet necessary consequences by integer SNF."""
from itertools import product
from math import gcd
from collections import Counter
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form

def val(x):
    assert x
    y=abs(int(x));return (y&-y).bit_length()-1

def inv2(a,b,c,d):
    g=gcd(gcd(a,b),gcd(c,d));det=a*d-b*c
    if not g:return []
    return ([val(g),val(det//g)] if det else [val(g)])

def normal(a,b):
    g=gcd(a,b);return (-b//g,a//g)

def cross():
    count=Counter(); sharp=Counter()
    for a,b,c,d in product(range(-4,5),repeat=4):
        av=inv2(a,b,c,d); radical=h=vD=0
        if len(av)==1:
            p,q=normal(*((a,b) if a or b else (c,d))); s,t=normal(*((a,c) if a or c else (b,d)))
            f=p*s+q*t
            if f: vD=val(f);h=int(vD>0)
            else: radical=1
        for k in (1,2,3):
            off=2**k;cv=inv2(a+off,b,c,d+off);e=sum(v>=k for v in av);B=sum(min(v,k) for v in av)
            gh=2-len(cv)+sum(v>k for v in cv); diff=gh-radical-h
            assert -e<=diff<=e and k*e<=B and h<=vD
            assert B+vD>=max(B,gh-radical+B-B//k)
            count[k]+=1
            if e and abs(diff)==e:sharp[k,(diff>0)]+=1
    print('2x2 matrices per b:',dict(sorted(count.items())),'nonzero border directional equality counts:',dict(sorted(sharp.items())))
    assert all(n==6561 for n in count.values()) and all((k,True) in sharp for k in (1,2,3)) and (2,False) in sharp

def mixed():
    rows=0; gains=0
    for b in (1,2,3):
      d=2**b
      for l,raw in product((2,3,4),product((0,1),repeat=3)):
       for level in (b+1,2*b+4):
        # Blocks -d ; nil chain l ; nil chain 2 ; 2^level−d. Upper coupling may be nonzero.
        n=l+4;A=Matrix.zeros(n);A[0,0]=-d;A[-1,-1]=2**level-d
        for i in range(1,l):A[i,i+1]= d if raw[(i-1)%3] else 1
        A[l+1,l+2]=d if raw[2] else 1
        if raw[0]:A[0,1]=1;A[0,l+1]=-1
        if raw[1]:A[l,-1]=1;A[l+2,-1]=-1
        C=A+d*Matrix.eye(n);diag=smith_normal_form(C,domain=ZZ).diagonal();vv=[val(x) for x in diag if x]
        assert n-len(vv)==1
        for q in (b+1,2*b+4):
            j=sum(v>b for v in vv);S=sum(min(q,max(0,v-b)) for v in vv);J=l;c=2
            cap=sum(a-1 for a in (l,2)[:j]);D=max(0,S-b*cap);alpha=val(2**level-d)
            assert D>=S-b*J+b*max(c-j,0) and D<=level
            assert b*(D//q)+min(b,D%q)<=alpha
            rows+=1;gains+=bool(D>max(0,S-b*J))
    print('mixed nil-plus-residual tests:',rows,'strict positive packet improvements vs total nil rank:',gains); assert gains>0

if __name__=='__main__':cross();mixed()
