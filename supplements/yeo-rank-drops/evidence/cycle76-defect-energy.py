"""Exact structural test, not a q33 exhaustive search. Requires SymPy."""
from random import Random
from collections import Counter
from sympy import Matrix, eye, zeros, diag, Rational
rng = Random(7604501)
tot = Counter()
def proj(cols, n):
    if not cols: return zeros(n)
    t=Matrix.hstack(*cols)
    return t*(t.T*t).inv()*t.T
def check(A,m,d=4):
    n=A.rows
    C=A+d*eye(n)
    P=proj(C.nullspace(),n)
    Z=A+d*P
    if Z[m:,:]!=zeros(n-m,n) or Z[:,m:]!=zeros(n,n-m):
        tot["nonlocalized_skipped"]+=1;return
    F=A[:m,:m];B=A[:m,m:];G=B*B.T
    H=proj(G.columnspace(),m)
    kb=G.col_join(d*eye(m)+F).nullspace();K=proj(kb,m)
    Q=-F*H+d*K
    wcols=B.T.columnspace()
    U=Matrix.hstack(*wcols) if wcols else zeros(n-m,0)
    assert (C*diag(eye(m),U)).rank()==m-len(kb)
    assert Q==d*P[:m,:m] and (F+Q)==Z[:m,:m]
    R=(F.T*F).trace()+G.trace()+d*(F*H).trace()-d*d*len(kb)
    assert R==(A.T*A).trace()-d*d*(n-C.rank())==(Z.T*Z).trace()
    J=(F+Q).T*Q*(F+Q)/d
    full=Z.T*P*Z
    assert full==diag(J,zeros(n-m)) and J.rank()==(P*Z).rank()
    tot["localized_verified"]+=1
    if B.rank():tot["coupled_boundary"]+=1
    if len(kb):tot["nonzero_pure_defect_kernel"]+=1
    if J.rank():tot["nonreducing"]+=1
    if A!=A.T:tot["asymmetric"]+=1
    if any(x.q>1 for x in Q):tot["nonintegral_Q"]+=1
    if R==0:tot["zero_excess"]+=1
for d in [2,3,4,6]:
    for j in range(12):
        A=Matrix(3,3,lambda i,k:rng.randrange(-3,4))
        check(A,3,d)
        # An independent pure exterior may add nullity but not excess.
        check(diag(A, -d, 0),3,d)
check(zeros(0),0)
for j in range(10):
    w=Matrix([1,rng.randrange(2,8)])
    # Integer matrix with right kernel w and primitive nonintegral projector.
    C=Matrix([[int(w[1]),-1],[0,0]])
    check(diag(C-4*eye(2), -4),2)
for j in range(64):
    D=4
    # rank-one integral projection ties three non-coordinate D axes to O;
    # then add a candidate nonsymmetric defect which annihilates its kernel.
    v=Matrix([1,1,rng.choice([-1,1]),0,rng.choice([-1,1])])
    A=-v*v.T
    for _ in range(2):
        l=Matrix([rng.randrange(-3,4) for k in range(4)]+[0])
        a,b,c=[rng.randrange(-2,3) for k in range(3)]
        r=Matrix([a,b,-(a+b)*v[2],c,0])
        A+=l*r.T
    check(A,D)
    # add pure clean cancellation modes independently; upper left F,G unchanged
    check(diag(A, -4,0),D)
# Rank-two boundary with signed Hadamard columns and mixed pure dimension.
H=Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
for j in range(10):
    p=[0,1,4,5,8,9,2,3,6,7]
    A=diag(H-2*eye(4), H-2*eye(4), zeros(2)).extract(p,p)
    for k in [4,5]:
        for i in range(6):
            A[i,k]+=rng.randrange(-3,4)
    check(A,6)
assert tot["localized_verified"]>200 and all(tot[k]>0 for k in
    ["coupled_boundary","nonintegral_Q","nonreducing","asymmetric","nonzero_pure_defect_kernel","zero_excess"])
print("exact integer/rational ambient-vs-core checks",dict(sorted(tot.items())))
# Complete endpoint-vs-intermediate lattice tests for G=4 on a rank-one
# interface. Include values above 2^35 to test high counts, not just orders.
from sympy import ZZ
from sympy.matrices.normalforms import smith_normal_form
def finite_layers(m):
    W=smith_normal_form(m,domain=ZZ)
    vs=[]
    for z0 in W.diagonal():
        z=abs(int(z0))
        if z:vs.append((z & -z).bit_length()-1)
    return [sum(v>=j for v in vs) for j in range(1,43)]
ct=diff=high=0
for h in [2,3,4,7,34,35,37,40]:
    for s in [0,1,2,4,16,2**h]:
        for b in [1,3,8]:
            tmp=[finite_layers(Matrix([[2,s,n],[0,(2**h)*b,0],[4//n,0,2]]))
                 for n in [4,2,1]]
            for j,(a,f,z) in enumerate(zip(*tmp),1):
                assert f <= (a+z+2)//2
                ct+=1;diff+=int(a!=f or f!=z);high+=int(j>=34 and f>0)
print("endpoint dyadic layer comparisons",ct,"unequal",diff,"nonzero intermediate layers at j>=34",high)
