"""Exact regression; no dependencies or network. The general proof is in the note."""
from fractions import Fraction
from itertools import product


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def minor2(a,i,j,k,l):
    return a[i][k]*a[j][l]-a[j][k]*a[i][l]


def adj(a):
    def co(i,j):
        u=[t for t in range(3) if t!=i]
        v=[t for t in range(3) if t!=j]
        return (-1)**(i+j)*minor2(a,*u,*v)
    return [[co(j,i) for j in range(3)] for i in range(3)]


def det3(a):
    b=adj(a)
    return sum(a[0][i]*b[i][0] for i in range(3))


def run(q):
    d=4
    chi=[[(-1)**(bin(i&x).count("1")%2) for x in range(d)] for i in (1,2,3,0)]
    a,b,c,u=chi
    keys=list(product(range(d),repeat=3))
    D={}
    for i,j,k in keys:
        z=-(u[i]*a[j]*a[k]+b[i]*u[j]*b[k]+c[i]*c[j]*u[k]+b[i]*a[j]*a[k])
        assert z%2==0
        D[i,j,k]=z//2
    T={s:int(s[0]^s[1]^s[2]==0) for s in keys}
    S={s:D[s]+q*T[s] for s in keys}
    assert sum(v*v for v in D.values())==64
    z=[[f[i]-q*((f[i]-u[i])//2) for i in range(d)] for f in chi[:3]]
    assert all(w[0]==1 for w in z)
    # Verify rational CP4 upper term by term in all original coordinates.
    for i,j,k in keys:
        m=(Fraction(q,4)*a[i]-Fraction(u[i]+b[i],2))*a[j]*a[k]
        m+=b[i]*(Fraction(q,4)*b[j]-Fraction(u[j],2))*b[k]
        m+=c[i]*c[j]*(Fraction(q,4)*c[k]-Fraction(u[k],2))
        m+=Fraction(q,4)*u[i]*u[j]*u[k]
        assert m==S[i,j,k]
    # Apply the three projections to raw arrays, no Fourier simplification.
    X=S.copy()
    for slot in range(3):
        Y={}
        for v in keys:
            repl=list(v)
            correction=0
            if v[slot]==0:
                for g in range(d):
                    repl[slot]=g
                    correction+=z[slot][g]*X[tuple(repl)]
            Y[v]=X[v]-correction
        X=Y
    assert all((X[v]-S[v])%(q*q)==0 for v in keys)
    for slot in range(3):
        for v in keys:
            w=list(v)
            def contract(g):
                w[slot]=g
                return z[slot][g]*X[tuple(w)]
            assert sum(contract(g) for g in range(d))==0
    t=-q
    m1=[[2,-1,1],[0,1,t-1],[1,t-2,0]]
    m2=[[0,1,t+1],[0,1,1],[t-1,0,0]]
    m3=[[-1,t,0],[t-1,0,0],[0,1,1]]
    assert [m1,m2,m3]==[[[-X[i,j,k] for k in (1,2,3)] for j in (1,2,3)] for i in (1,2,3)]
    assert det3(m2)==-t*(t-1)!=0
    p=matmul(matmul(m1,adj(m2)),m3)
    r=matmul(matmul(m3,adj(m2)),m1)
    w=[[p[i][j]-r[i][j] for j in range(3)] for i in range(3)]
    predicted=[[1,1,t+1],[0,0,0],[1-t,1,1]]
    assert w==[[t*t*(t-2)*v for v in row] for row in predicted]
    assert minor2(w,0,2,0,1)==t**5*(t-2)**2!=0
    assert det3(w)==0
    print(f"Q={q}: integral B, residual²=64, 3 surviving modes of size 3, "
          f"CP4 decomposition, rank-2 commutator.")


if __name__=="__main__":
    for q in (2,3,4,5,6,8,12,16,27,64,250,251,256,1024,10001,16384):
        run(q)

