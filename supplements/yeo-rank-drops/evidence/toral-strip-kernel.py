"""Exact modular kernel counts for arbitrary signed strip boundary couplings."""
from random import Random

def kernel_log(C,p,m):
    mod=p**m
    A=[[a%mod for a in row] for row in C]
    n=len(A); total=0
    def val(a):
        if not a:return m
        k=0
        while a%p==0:k+=1;a//=p
        return k
    for i in range(n):
        v,r,c=min((val(A[j][k]),j,k) for j in range(i,n) for k in range(i,n))
        if v==m:return total+m*(n-i)
        total+=v
        A[i],A[r]=A[r],A[i]
        for row in A:row[i],row[c]=row[c],row[i]
        d=p**v
        unit=A[i][i]//d
        inv=pow(unit,-1,mod)
        A[i]=[(a*inv)%mod for a in A[i]]
        assert A[i][i]==d
        for j in range(i+1,n):
            assert A[j][i]%d==0
            f=A[j][i]//d
            for k in range(i,n):A[j][k]=(A[j][k]-f*A[i][k])%mod
        # pivot-column cleared; clearing pivot row would not change remaining submatrix
        assert all(A[j][i]==0 for j in range(i+1,n))
    return total

def make(B,L,S,Q,T,l):
    k=len(B); n=k+2*l; C=[[0]*n for _ in range(n)]
    for i in range(k):
        for j in range(k):C[2*l+i][2*l+j]=B[i][j]
    u=(1,1);v=(1,-1)
    for h in range(l):
        for i in range(2):C[2*h+i][2*h+i]=2
        if h+1<l:
            for i in range(2):
                for j in range(2):
                    C[2*h+i][2*(h+1)+j]=u[i]*v[j]
                    C[2*(h+1)+j][2*h+i]=u[i]*v[j]
    for j in range(k):
        for i in range(2):
            C[i][2*l+j]+=v[i]*L[j]
            C[2*(l-1)+i][2*l+j]+=u[i]*S[j]
            C[2*l+j][i]+=Q[j]*v[i]
            C[2*l+j][2*(l-1)+i]+=T[j]*u[i]
    return C

def energy(C):return sum((a-4*(i==j))**2 for i,row in enumerate(C) for j,a in enumerate(row))
rng=Random(731773)
cnt=parity=energy_count=0
for case in range(400):
    k=rng.randint(1,5)
    B=[[rng.randint(-4,4) for _ in range(k)] for _ in range(k)]
    L,S,Q,T=[[rng.randint(-4,4) for _ in range(k)] for _ in range(4)]
    l=rng.randint(2,7); C=make(B,L,S,Q,T,l); short=make(B,L,S,Q,T,1); rr=1 if l%2 else 2; same=make(B,L,S,Q,T,rr)
    assert energy(C)-energy(short)==16*(l-1)
    energy_count+=1
    for m in (2,3,4,5,7,9,16,21,35):
        assert kernel_log(C,2,m)-kernel_log(short,2,m)==m*(l-1)
        cnt+=1
    for p,m in [(2,1),(2,2),(2,7),(3,1),(3,2),(3,5),(5,1),(5,4),(7,2),(11,2)]:
        assert kernel_log(C,p,m)-kernel_log(same,p,m)==m*(l-rr)
        parity+=1
print(f"PASS: {energy_count} energy identities; {cnt} exact 2-adic kernel ratios; {parity} same-parity prime-power ratios.")
