"""Exact physical-coordinate regression for all 49,152 labeled minimal residuals."""
from itertools import permutations, product
from fractions import Fraction
from check_klein_sharp_grid import adj, matmul, det3


chars=[tuple((-1)**(bin(i&x).count("1")%2) for x in range(4)) for i in (1,2,3,0)]
words=list(product(range(4),repeat=3))


def certify_witness(q):
    a,b,c,u=chars
    S={};D={}
    for i,j,k in words:
        d2=-(u[i]*a[j]*a[k] + b[i]*u[j]*b[k] + c[i]*c[j]*u[k]
              + b[i]*c[j]*a[k])
        assert d2%2==0
        D[i,j,k]=d2//2
        val=d2//2 + q*int((i^j^k)==0)
        S[i,j,k]=val
        cp=(Fraction(q,4)*a[i]-Fraction(u[i],2))*a[j]*a[k]
        cp+=b[i]*(Fraction(q,4)*b[j]-Fraction(u[j],2))*b[k]
        cp+=c[i]*c[j]*(Fraction(q,4)*c[k]-Fraction(u[k],2))
        cp+=Fraction(q,4)*u[i]*u[j]*u[k]-Fraction(b[i]*c[j]*a[k],2)
        assert cp==val
    assert sum(y*y for y in D.values())==64
    zv=[[v[i]-q*((v[i]-u[i])//2) for i in range(4)] for v in (a,b,c)]
    X=S.copy()
    for where in range(3):
        assert zv[where][0]==1
        old=X; X={}
        for w in words:
            v=list(w);corr=0
            if w[where]==0:
                for j in range(4):
                    v[where]=j;corr+=zv[where][j]*old[tuple(v)]
            X[w]=old[w]-corr
    assert all((X[w]-S[w])%(q*q)==0 for w in words)
    for where in range(3):
        for w in words:
            v=list(w);tmp=0
            for j in range(4):
                v[where]=j;tmp+=zv[where][j]*X[tuple(v)]
            assert tmp==0
    t=-q
    m1=[[2,-1,1],[1,0,t],[0,t-1,-1]]
    m2=[[0,1,t+1],[-1,2,0],[t,-1,1]]
    m3=[[-1,t,0],[t-2,1,-1],[1,0,2]]
    assert [m1,m2,m3]==[[[-X[i,j,k] for k in (1,2,3)] for j in (1,2,3)] for i in (1,2,3)]
    p=matmul(matmul(m1,adj(m2)),m3);r=matmul(matmul(m3,adj(m2)),m1)
    W=[[p[i][j]-r[i][j] for j in range(3)] for i in range(3)]
    assert det3(m2)==-(2*t*t+t-2)!=0
    assert det3(W)==-2*t**5*(t-2)**3*(2*t*t+t-2)!=0
    print(f"Q={q}: three projection kernels, integral B, CP<=5, invertible 3x3 relative commutator.")


def all_residuals():
    # Literal signed bytes in the original fixed group basis: not a hash,
    # not quotienting by coordinate permutations.
    seen=set()
    for a,b,c,u in permutations(chars):
        bs=(b,a,a)
        others=(c,c,b)
        bits=[];carriers=[];trips=[]
        for i,j,k in words:
            sub=(i,j,k)
            bits.append(sum(((bs[n][sub[n]]*others[n][sub[n]]<0)<<n)
                            for n in range(3)))
            carriers.append(b[i]*a[j]*a[k])
            trips.append((u[i]*a[j]*a[k],b[i]*u[j]*b[k],c[i]*c[j]*u[k]))
        free=[tuple(carriers[j]*(1-2*((f>>bits[j])&1)) for j in range(64))
              for f in range(256)]
        for signs in product((-1,1),repeat=3):
            lead=tuple(sum(e*y for e,y in zip(signs,w)) for w in trips)
            # Every raw-array contraction needed by the all-Q proof, across
            # all candidates, not just the two tensor-rank witnesses.
            tests=[]
            zz=[0,1,2,3]
            for where,ci in enumerate((a,b,c)):
                alpha=tuple((u[j]-ci[j])//(2*signs[where]) for j in zz)
                assert alpha[0]==0 and ci[0]==1
                for j,l in product(zz,repeat=2):
                    idxs=[]
                    for g in zz:
                        w=list((j,l))
                        w.insert(where,g)
                        idxs.append(16*w[0]+4*w[1]+w[2])
                    tests.append((*idxs,ci,alpha,ci[j]*ci[l]))
            for rem in free:
                doubled=tuple(x+y for x,y in zip(lead,rem))
                assert not any(z%2 for z in doubled)
                arr=tuple(z//2 for z in doubled)
                assert sum(z*z for z in arr)==64
                for i0,i1,i2,i3,v,al,tgt in tests:
                    w,x,y,z=arr[i0],arr[i1],arr[i2],arr[i3]
                    assert w*v[0]+x*v[1]+y*v[2]+z*v[3]==0
                    assert w*al[0]+x*al[1]+y*al[2]+z*al[3]==tgt
                key=bytes(z+2 for z in arr)
                assert key not in seen
                seen.add(key)
    assert len(seen)==49152
    print("49,152 distinct integral arrays of energy 64; all 4,718,592 original-coordinate zero/lift identities passed.")


if __name__=="__main__":
    all_residuals()
    for q in (2,3,4,5,6,8,12,16,27,64,249,250,251,256,257,1024,16384):
        certify_witness(q)

