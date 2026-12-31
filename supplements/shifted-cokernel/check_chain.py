"""Independent exact controls for the long-chain notes, Python 3.12 + SymPy 1.14.
Run from the directory containing this script. No network or input files.
The two implementations use separately constructed matrices.
"""
from itertools import combinations, permutations
from math import gcd, prod
from functools import reduce
import sys

B = [[0,0,0,0,1], [0,0,0,0,1], [1,0,1,1,4],
     [0,0,1,1,4], [1,1,4,4,17]]
u = (1,1,4,4,17)

def transpose(a):
    return [list(r) for r in zip(*a)]

def multiply(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]

def outer(x,y,scale=1):
    return [[scale*a*b for b in y] for a in x]

def shift(a,d):
    return [[z+d*(i==j) for j,z in enumerate(r)] for i,r in enumerate(a)]

def power(a,k):
    z = shift([[0]*len(a) for _ in a],1)
    for _ in range(k):
        z=multiply(z,a)
    return z

def norm2(a):
    return sum(x*x for row in a for x in row)

def square_minor(a,I,J):
    # Leibniz formula, no divisions, no elimination.
    s=0
    for p in permutations(J):
        inv=sum(x>y for i,x in enumerate(p) for y in p[i+1:])
        s+=(-1)**inv*prod(a[i][j] for i,j in zip(I,p))
    return s

def gcd_minors(a,k):
    subs=list(combinations(range(len(a)),k))
    return gcd(*(square_minor(a,I,J) for I in subs for J in subs))

def char_coeffs(a):
    # Coefficient at degree n-i is the signed sum of principal i-minors.
    return [(-1)**i*sum(square_minor(a,J,J) for J in combinations(range(len(a)),i))
            for i in range(len(a)+1)]

def adj(a):
    subs=[tuple(j for j in range(len(a)) if j!=i) for i in range(len(a))]
    return [[(-1)**(i+j)*square_minor(a,J,I) for j,J in enumerate(subs)]
            for i,I in enumerate(subs)]

def engine1(t):
    a,b = 17*t+1,19*t+1
    d = 19*a
    g = gcd(2,d)
    A = [[-B[i][j]-t*u[i]*u[j] for j in range(5)] for i in range(5)]
    C = shift(A,d)
    Y = 24548*t*t+2888*t+85
    v = [d*b,d*b,Y+b,Y,d*d]
    w = [d+2,d-2,4*d,4*d,17*d]
    wp = [x//g for x in w]
    assert 17*v[3]-4*v[4]==1 and gcd(*v)==1
    assert 17*d-4*w[2]==d and gcd(*w)==g and gcd(*wp)==1
    assert char_coeffs(A)==[1,d,0,0,0,0]
    assert norm2(A)==d*d+1 and sum(power(A,2)[i][i] for i in range(5))==d*d
    assert multiply(C,transpose([v]))==[[0]]*5
    assert multiply([w],C)==[[0]*5]
    assert gcd_minors(A,5)==gcd_minors(C,5)==0
    T = gcd_minors(C,4)
    h = sum(x*y for x,y in zip(v,wp))
    assert gcd_minors(A,4)==a and T==a*g and h*T==d**4
    assert adj(C)==power(A,4)==outer(v,w,a)
    end=multiply(power(A,3),C)
    assert end==outer([0,0,1,-1,0],[1,-1,0,0,0],a)
    assert norm2(end)==4*a*a and norm2(multiply(A,end))==0
    assert 2*d*(d-1)<h and 2*(d-1)*T<d**3 and T<d*d<d*(d+1)
    # The only skew pair has indices 0,2. Test all surviving tail minors.
    tail=[1,3,4]
    minors=[v[i]*wp[j]-v[j]*wp[i] for i,j in combinations(tail,2)]
    assert any(minors)
    # Check the very inequalities used in the integer height proof.
    i,j=next((i,j) for i,j in combinations(tail,2) if v[i]*wp[j]!=v[j]*wp[i])
    if v[i]*wp[j]<v[j]*wp[i]:
        i,j=j,i
    U=[0]*5
    U[i],U[j]=-v[j],v[i]
    dot=lambda x,y: sum(i*j for i,j in zip(x,y))
    L=dot(v,v)
    z=[L*y-h*x for x,y in zip(v,wp)]
    Z=dot(z,z)
    bb=[-dot(row,z) for row in A]
    assert dot(v,z)==dot(v,U)==0 and dot(U,wp)>=1 and dot(U,U)<=L
    assert dot(bb,bb)<=Z and dot(U,bb)>=d*L
    assert h*dot(v,bb)==d*Z-dot(z,bb)>(d-1)*Z
    assert 2*d*dot(v,bb)<=Z
    return A,C,d,T,h,v,wp,minors

def engine2(t):
    import sympy as sp
    from sympy.matrices.normalforms import smith_normal_form
    # Direct entry formulas, independent of B + t uu^T, v,w and their gcds.
    d = 323*t+19
    A = -sp.Matrix([
        [t,t,4*t,4*t,17*t+1],
        [t,t,4*t,4*t,17*t+1],
        [4*t+1,4*t,16*t+1,16*t+1,68*t+4],
        [4*t,4*t,16*t+1,16*t+1,68*t+4],
        [17*t+1,17*t+1,68*t+4,68*t+4,289*t+17]])
    C = A+d*sp.eye(5)
    assert A.rank()==C.rank()==4 and C.rank()==(C**2).rank()
    assert A.charpoly().all_coeffs()==[1,d,0,0,0,0]
    assert (A.T*A).trace()-d*d==1 and (A*A).trace()==d*d
    assert [(A**k).rank() for k in (1,2,3,4,5)]==[4,3,2,1,1]
    diag=[abs(int(x)) for x in smith_normal_form(C,domain=sp.ZZ).diagonal()]
    T=prod(x for x in diag if x)
    def primitive(M):
        x,=M.nullspace()
        z=[int(t*sp.ilcm(*(u.q for u in x))) for t in x]
        return [v//gcd(*z) for v in z]
    v,w=primitive(C),primitive(C.T)
    return A.tolist(),C.tolist(),d,T,abs(sum(x*y for x,y in zip(v,w))),v,w,diag

def symbolic():
    import sympy as sp
    t,x=sp.symbols("t x",integer=True)
    a,b = 17*t+1,19*t+1
    d=19*a
    A=-sp.Matrix(B)-t*sp.Matrix(u)*sp.Matrix(u).T
    C=A+d*sp.eye(5)
    y=24548*t*t+2888*t+85
    v,w=sp.Matrix([d*b,d*b,y+b,y,d*d]),sp.Matrix([d+2,d-2,4*d,4*d,17*d])
    def vanishes(M):
        return all(sp.expand(e)==0 for e in M)
    assert sp.expand((A.T*A).trace()-d*d-1)==0
    assert sp.expand((A*A).trace()-d*d)==0
    assert sp.expand(A.charpoly().as_expr(x)-x**4*(x+d))==0
    assert vanishes(C*v) and vanishes(w.T*C)
    assert sp.expand(v.dot(w)-19*d**3)==0 and sp.expand(17*y-4*d*d-1)==0
    assert vanishes(A**4-a*v*w.T)
    assert vanishes(A**3*C-a*sp.Matrix([0,0,1,-1,0])*sp.Matrix([[1,-1,0,0,0]]))
    assert vanishes(C.adjugate(method="berkowitz")-a*v*w.T)
    print("Symbolic polynomial identities over ZZ[t] passed, including all 25 adjugate entries.")

def controls():
    # Rank-budget failure from Cycle 19. Its zero Jordan chain has length 3.
    a=[[0,0,0,-1],[0,0,0,-1],[-1,0,-2,-4],[-1,-1,-4,-9]]
    w=[1,1,5,11]
    for k in [0,1,2,3,7,20,10**6]:
        d=11+148*k
        A=[[x-k*w[i]*w[j] for j,x in enumerate(row)] for i,row in enumerate(a)]
        C=shift(A,d)
        assert char_coeffs(A)==[1,d,0,0,0] and norm2(A)==d*d+1
        assert gcd_minors(C,3)==gcd_minors(A,3)==1
        assert norm2(multiply(power(A,3),C))==0
        assert 0<4*norm2(multiply(power(A,2),C))<=d*d
    print("Seven independent Cycle 19/20 noncoordinate controls passed.")
    for d in (2,4,6,11,15):
        A=[[-d,0,0],[0,0,1],[0,0,0]]
        C=shift(A,d)
        assert norm2(A)==d*d+1 and gcd_minors(C,2)==d*d
    print("Five short-chain boundary controls passed (T=d^2, so the long-chain hypothesis matters).")

if __name__=="__main__":
    import sympy as sp
    print("Python",sys.version.split()[0],"SymPy",sp.__version__)
    assert __debug__, "Do not use -O"
    symbolic()
    cases=[0,1,2,3,4,5,7,11,19,100,10**6,10**18+1]
    for t in cases:
        p,q=engine1(t),engine2(t)
        assert p[:7]==q[:7]
        print(f"t={t} d={p[2]} T={p[3]} h={p[4]} Smith_abs={q[7]} tail_minors={p[7]}")
        if t==1:
            print(f"A={p[0]}\nv={p[5]}\nw_primitive={p[6]}")
    print(f"{len(cases)} independent Leibniz-minor vs Smith computations agree.")
    controls()
