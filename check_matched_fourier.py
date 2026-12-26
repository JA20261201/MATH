"""Exact rational/cyclotomic replay of ternary Fourier completion.

Pairs (a,b) represent a+b*w in Q[w]/(w²+w+1). This finite check is
not a substitute for the general Fourier proof or a global optimum proof.
"""
from fractions import Fraction as F
from itertools import product, combinations

if not __debug__:
    raise SystemExit("Verification requires Python without -O/-OO; assertions are disabled.")

def q(x): return (F(x),F(0))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def mul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
def prod(xs):
    r=q(1)
    for x in xs: r=mul(r,x)
    return r
def total(xs):
    r=q(0)
    for x in xs: r=add(r,x)
    return r
def vec(x): return tuple(q(i) for i in x)
def delta(t): return vec(int(i==t) for i in range(3))
OMEGA=[q(1),(F(0),F(1)),(F(-1),F(-1))]
WORDS=list(product(range(3),repeat=4))
D=[(t,t,t) for t in range(3)]
B=[(t,(t+1)%3,(t+2)%3) for t in range(3)]
C=[(t,(t+2)%3,(t+1)%3) for t in range(3)]

def matrix_rank(M):
    M=[list(map(F,row)) for row in M]; r=0
    for j in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][j]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        a=M[r][j]; M[r]=[x/a for x in M[r]]
        for i in range(r+1,len(M)):
            a=M[i][j]
            if a: M[i]=[x-a*y for x,y in zip(M[i],M[r])]
        r+=1
    return r

def check(d,S,h):
    tau=F(d); v=[F(1),1/tau,F(0)]
    target={w: F(0) for w in WORDS}
    for t in range(3):
        for a in range(3):
            target[(a,)+D[t]]=(v[a] if t in S else F(int(a==0)))
            target[(a,)+B[t]]=tau*v[a]
            target[(a,)+C[t]]=F(int(a==2))
    def unscale(f): return tuple(mul(q(tau if i==h else 1),x) for i,x in enumerate(f))
    terms=[]
    for l in range(3):
        f=unscale(tuple(OMEGA[l*i%3] for i in range(3)))
        terms.append((vec(a/3 for a in v),f,f,f))
    for w in C:
        terms.append((vec((F(-1),-1/tau,1/tau)),)+tuple(unscale(delta(i)) for i in w))
    for t in range(3):
        if t in S: continue
        lam=tau**3 if t==h else 1; q_t=1/lam if t==h else F(1)
        first=vec(q_t*(F(int(a==0))-lam*v[a]) for a in range(3))
        f=unscale(delta(t)); terms.append((first,f,f,f))
    assert len(terms)==9-len(S)
    for w in WORDS:
        assert q(target[w])==total(prod(f[i] for f,i in zip(t,w)) for t in terms)
    for j in (1,2,3):
        rem=[k for k in (1,2,3) if k!=j]
        M=[[F(0)]*9 for _ in range(9)]
        for w in WORDS: M[3*w[0]+w[j]][3*w[rem[0]]+w[rem[1]]]=target[w]
        assert matrix_rank(M)==9-len(S)

if __name__=='__main__':
    n=0
    for d in range(2,13):
        for m in (1,2):
            for S in combinations(range(3),m):
                for h in set(range(3))-set(S): check(d,S,h); n+=1
    print(f'Exact Q(w) replay: {n} Fourier decompositions; 81 entries and all three balanced ranks each.')
