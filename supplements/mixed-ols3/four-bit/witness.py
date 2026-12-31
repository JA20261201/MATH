#!/usr/bin/env python3
"""Exact quadratically small-energy witness; Python standard library only."""
from fractions import Fraction
from itertools import product

def rank(mat):
    A = [list(map(Fraction,row)) for row in mat]
    r = 0
    for j in range(len(A[0])):
        p = next((i for i in range(r,len(A)) if A[i][j]),None)
        if p is None: continue
        A[r],A[p] = A[p],A[r]
        for i in range(r+1,len(A)):
            a = A[i][j]/A[r][j]
            A[i] = [x-a*y for x,y in zip(A[i],A[r])]
        r += 1
        if r == len(A): break
    return r

def tests():
    words = list(product(range(3),repeat=4))
    code = [(i,j,(i+j)%3,(2*i+j)%3) for i,j in product(range(3),repeat=2)]
    T = [int(w in code) for w in words]
    R = {4:1,15:1,20:1,41:1,52:1,64:1,75:-2}
    B = {27:1,62:1}
    assert sum(r*r for r in R.values())==10
    X = [2*t+R.get(i,0)+16*B.get(i,0) for i,t in enumerate(T)]
    # Each invertible 2x2 matrix takes the four coordinate covectors to all
    # four, up to independent nonzero scalars. Compute their induced cut action.
    forms=[(1,0),(0,1),(1,1),(2,1)]
    actions=set()
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3==0: continue
        P=[]
        for i,j in forms:
            t=((i*a+j*c)%3,(i*b+j*d)%3)
            (k,),=[(k,) for k,(u,v) in enumerate(forms) if
                        t==((u%3),(v%3)) or t==((2*u)%3,(2*v)%3)]
            P.append(k)
        def perm_cut(k):
            left={P[0],P[k]}
            if 0 not in left:left=set(range(4))-left
            return next(x for x in left if x)
        actions.add(tuple(perm_cut(k) for k in (1,2,3)))
    assert len(actions)==6
    print("induced permutations of the three balanced cuts",len(actions))
    def allranks(x):
        rk=[]
        for j in range(1,4):
            other=[k for k in (1,2,3) if k!=j]
            a = [[0]*9 for _ in range(9)]
            for w,z in zip(words,x):
                a[3*w[0]+w[j]][3*w[other[0]]+w[other[1]]]=z
            rk.append(rank(a))
        return rk
    assert allranks(X)==[6,6,8]
    print("energy 10, one common correction, three exact ranks",allranks(X))
    delete={words.index(w) for w in code[:3]}
    y=[2*t if i not in delete else 0 for i,t in enumerate(T)]
    assert sum((v-2*t)**2 for v,t in zip(y,T))==12
    assert allranks(y)==[6,6,6] and sum(x!=0 for x in y)==6
    print("energy 12, deletion witness, three exact ranks",allranks(y),"six pure coordinate terms")
if __name__=="__main__":tests()
