#!/usr/bin/env python3
"""Exhaust the old extremal-density exceptional-host masks in their actual signs."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy
from sympy import Matrix, eye, zeros
from sympy.matrices.normalforms import hermite_normal_form
r=runpy.run_path(str(Path(__file__).with_name('primitive-islands.py')))
hd=Matrix([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2

def solve(A,b):
    # The columns of H are exactly a Z-basis for im_Z A.
    H=hermite_normal_form(A)
    x=(H.T*H).inv()*H.T*b
    return H*x==b and all(z.q==1 for z in x)

for n in (14,16):
    raw=r['host']('S',n);H=Matrix(raw);adj=r['bitmasks'](raw)
    ct=Counter()
    for O0 in combinations(range(n),11):
        O=list(O0);mask=sum(1<<x for x in O);miss=((1<<n)-1)^mask
        if r['comp'](mask,adj)!=mask:continue
        B=sum((adj[i]&miss).bit_count() for i in O)
        if B!=12:continue
        marked=r['peel']([adj[i]&miss for i in O]);pending=miss
        while pending:
            c=r['comp'](pending,adj)
            if c&~marked==0:break
            pending^=c
        if pending:continue
        M=list(r['bits'](miss)); S=H.extract(O,O);X=H.extract(O,M)
        if n==14:Y=X
        else:
            leaves=[i for i in range(X.cols) if any(X[:,i])]
            assert len(leaves)==4
            Z=X[:,leaves];v,=Z.nullspace()
            assert all(abs(z)==1 for z in v)
            T=Matrix.diag(*list(v))*hd
            Y=(Z*T)[:,1:]
        assert Y.shape==(11,3) and all(z.q==1 for z in Y)
        Y=Matrix(Y.rows,Y.cols,[int(z) for z in Y])
        assert X*X.T==Y*Y.T and S*Y==zeros(11,3) and Y.T*Y==4*eye(3)
        assert 4*eye(11)-S*S==Y*Y.T
        rays=[]
        for i in range(11):
            a=Y.row(i)
            if any(a):
                assert sum(z*z for z in a)==2
                rays.append(tuple(a if next(z for z in a if z)!=-1 else -a))
        assert len(rays)==len(set(rays))==6 and abs(hermite_normal_form(Y.T).det())==2
        A=(2*eye(11)+S).col_join(Y.T); b=(-Y).col_join(-2*eye(3))
        assert solve(A,b)
        ct['masks']+=1;ct['integral_functionals']+=3
        # Independently use the original parity-reversed entire host -H.
        A=(2*eye(11)-S).col_join(-Y.T);b=Y.col_join(-2*eye(3))
        assert solve(A,b)
        ct['reverse_functionals']+=3
    assert ct['masks']==n
    print(f'S{n}:',dict(sorted(ct.items())))
print('Every surviving maximum-density exceptional cut admits the certified three-axis host.')
