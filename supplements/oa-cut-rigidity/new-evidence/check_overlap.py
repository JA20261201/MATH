"""Exact cross-check. Python 3, SymPy only for symbolic identities."""
import itertools
from collections import defaultdict
from fractions import Fraction as F
import sympy as S

q,x,y,z,l=S.symbols('q x y z l', nonzero=True)
e0,e1,e2=[S.eye(3).col(i) for i in range(3)]
def M(x,y,z): return S.Matrix([[x,q*z,0],[0,y,q*x],[q*y,0,0]])
four=x*e1*(-e0/q-e1+q*e2).T+y*(-e0-e1/q+q*e2)*e0.T+(x+y)*(e0+e1/q)*(e0+q*e1).T+q*(z-x-y)*e0*e1.T
assert (four-M(x,y,z)).applyfunc(S.cancel)==S.zeros(3)
U,V,W=M(1,1,1),M(0,1,2),M(0,0,1)
assert S.expand((V-l*U).det()-q**3*(-l)*(1-l)*(2-l))==0
L,K=V*U.inv(),W*U.inv()
assert (L*K-K*L-S.Matrix([[0,0,1/q],[1/q,0,-1/q**2],[0,0,0]])).applyfunc(S.cancel)==S.zeros(3)
print('Symbolic Laurent identity, generalized characteristic polynomial and commutator: PASS')

def verify(m,Q,d,wanted):
    assert Q>=2 and d%Q==0
    G=list(itertools.product(range(3), repeat=m))
    def add(*vs): return tuple(map(lambda k: k%3,map(sum,zip(*vs))))
    def neg(v): return tuple(-k%3 for k in v)
    def word(s,j): return s,j,add(s,j),add(s,s,j)
    code={word(s,j) for s in G for j in G}; n=len(code)
    for a,b in itertools.combinations(range(4),2):
        assert len({(u[a],u[b]) for u in code})==n
    touched=set(); B={}; R={}; atoms=[]
    def atom(*dims): atoms.append(dims)
    def basis(v): return {v:F(1)}
    count=0
    for a,b in zip(G[::2],G[1::2]):
        delta=add(b,neg(a)); rem=set(G)
        while rem:
            base=min(rem); J=[base,add(base,delta),add(base,delta,delta)]
            rem-=set(J)
            if count==wanted: continue
            count+=1
            for t in range(3):
                u=word(b,J[t]); assert u not in touched; touched.add(u)
                u=(a,)+u[1:]; assert u not in B and u not in code;B[u]=1
            for t in range(2):
                u=word(a,J[t]); assert u not in touched; touched.add(u)
                u=(b,)+u[1:]; assert u not in R and u not in code;R[u]=d//Q
            v={a:F(1),b:F(1,Q)}
            A=J; D=[add(a,j) for j in J]; H=[add(a,a,j) for j in J]
            atom(v,basis(A[0]),basis(D[1]),{H[0]:F(-1,Q),H[1]:-1,H[2]:Q})
            atom(v,basis(A[1]),{D[0]:-1,D[1]:F(-1,Q),D[2]:Q},basis(H[0]))
            atom(v,{A[0]:1,A[1]:1},{D[0]:1,D[1]:F(1,Q)},{H[0]:1,H[1]:Q})
            atom(v,{A[0]:-Q,A[1]:-Q,A[2]:Q},basis(D[0]),basis(H[1]))
    assert count==wanted
    for u in code-touched: atom(*map(basis,u))
    assert len(atoms)==n-wanted
    actual=defaultdict(F)
    for atom_ in atoms:
        for entry in itertools.product(*(v.keys() for v in atom_)):
            coef=F(1)
            for v,k in zip(atom_,entry): coef*=v[k]
            actual[entry]+=coef
    expected=defaultdict(F)
    for u in code: expected[u]+=1
    for u,v in B.items(): expected[u]+=Q*v
    for u,v in R.items(): expected[u]+=F(v,d)
    assert {u:c for u,c in actual.items() if c}=={u:c for u,c in expected.items() if c}
    assert sum(v*v for v in R.values())==2*wanted*(d//Q)**2
    print('PASS',dict(h=len(G),Q=Q,d=d,trades=wanted,terms=len(atoms),energy=sum(v*v for v in R.values())))
for params in [(1,2,2,1),(1,3,3,1),(1,2,4,1),(2,2,2,0),(2,4,4,5),(2,3,3,12),(2,3,9,12),(3,4,4,117)]:
    verify(*params)
