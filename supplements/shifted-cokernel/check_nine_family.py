#!/usr/bin/env python3
"""Independent construction with two rational blocks, different from check_nine.py.
Uses SymPy for Smith, symbolic, matrix, polynomial and characteristic identities.
"""
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from math import gcd,prod
from pathlib import Path
import runpy
LITERAL=runpy.run_path(str(Path(__file__).with_name("check_nine.py")))["A"]
def check():
    K=sp.Matrix([[-3,-3,-4,-4],[-3,-3,-4,-4],[21,-4,3,3],[-4,-4,3,3]])
    J=sp.Matrix([[9,-17,-17,1],[27,-7,-7,3],[-17,-7,-7,3],[1,3,3,5]])
    N=sp.diag(K/25,J/44,0);I=sp.eye(9)
    u=sp.Matrix([132,132,176,176,25,75,75,125,1100]);U=u.dot(u)
    assert U==1334300 and N.rank()==6 and not any(N**4)
    assert sp.trace(N.T*N)==2 and sp.trace(K*K.T)==25**2 and sp.trace(J*J.T)==44**2
    assert K.rank()==J.rank()==3
    a=N*u;b=(N**2)*u;c=N.T*u
    assert list(a)==[-88,-88,132,0,-50,0,-25,25,0]
    assert list(b)==[0,0,-44,44,0,-25,25,0,0]
    assert list(c)==[88,-88,0,0,25,-25,-25,25,0]
    assert not any(N*b) and not any(N.T*c)
    assert u.dot(a)==u.dot(b)==0
    t=sp.symbols('t',integer=True); alpha=(157+1100*t)/sp.Integer(1100); d=alpha*U; A=N-alpha*u*u.T;C=d*I+A
    assert sp.simplify(A.subs(t,0)-sp.Matrix(LITERAL))==sp.zeros(9)
    assert sp.simplify(A-sp.Matrix(LITERAL)+t*u*u.T)==sp.zeros(9)
    assert sp.expand(sp.trace(A.T*A)-d*d)==2
    v=d*d*u-d*a+b; w=d*u-c
    assert not any(sp.expand(z) for z in C*v) and not any(sp.expand(z) for z in w.T*C)
    assert sp.expand(w.dot(v)-d**3*U)==0
    print('Symbolic identities pass: integral family, two nilpotent 4-blocks, energy, all moments, both shifted-kernel lines and pairing.')
    for k in (0,1,2,3,7,55,1213,10**6):
        kk=157+1100*k; shift=1213*kk
        B=A.subs(t,k); M=C.subs(t,k)
        assert B.rank()==7 and M.rank()==8
        assert B.charpoly().all_coeffs()==[1,shift]+[0]*8
        sv=[abs(int(x)) for x in smith_normal_form(M,domain=sp.ZZ).diagonal()]
        assert prod(x for x in sv if x)==kk*shift**4
        if not k:
            assert sv==[1]*6+[157,shift**4,0]
            assert [(B**j).rank() for j in range(1,6)]==[7,5,3,1,1]
        x,y=v.subs(t,k),w.subs(t,k)
        assert gcd(*x)==275 and gcd(*y)==4
        Z=(sp.Rational(shift**5,U)*x*y.T)
        assert all(sp.denom(z)==1 for z in Z) and gcd(*Z)==kk*shift**4
        # Independent from the characteristic/adjugate proof: every Berkowitz cofactor
        # at two parameter values vs the rational-block closed form.
        if k in (0,1):assert M.adjugate(method='berkowitz')==Z
        print(f't={k}, d={shift}: exact Smith order = {kk}*d^4; primitive gcds=275,4')
    print('Exact t=0,1 adjugates checked entrywise. All eight Smith controls pass.')
if __name__=='__main__':
    assert __debug__;check()
