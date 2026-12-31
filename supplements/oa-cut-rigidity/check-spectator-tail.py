#!/usr/bin/env python3
"""Exact residue-field diagnostics; all conclusions are proved in the note."""
from itertools import product
from random import Random


class Field:
    """Small polynomial-basis extension of F_l; ordinary F_l in degree one."""
    def __init__(self, l, poly):
        e = len(poly) - 1
        self.l, self.q = l, l ** e
        q = self.q
        def ds(x):
            return [(x // l**j) % l for j in range(e)]
        vals = [ds(x) for x in range(q)]
        def pack(coeffs):
            return sum((v % l) * l**i for i, v in enumerate(coeffs))
        self.add = [[pack([a + b for a,b in zip(x,y)]) for y in vals] for x in vals]
        self.neg = [pack([-a for a in x]) for x in vals]
        def mul(x,y):
            arr = [0] * (2*e-1)
            for i,a in enumerate(x):
                for j,b in enumerate(y):
                    arr[i+j] += a*b
            for i in range(2*e-2,e-1,-1):
                for j in range(e):
                    arr[i-e+j] -= arr[i] * poly[j]
            return pack(arr[:e])
        self.mul = [[mul(x,y) for y in vals] for x in vals]
        self.inv = [0] + [next(k for k in range(1,q) if self.mul[x][k] == 1) for x in range(1,q)]

    def rank(self,a):
        a = [row[:] for row in a]
        h,w = len(a),len(a[0])
        i=0
        for j in range(w):
            k=next((k for k in range(i,h) if a[k][j]), None)
            if k is None: continue
            a[i],a[k]=a[k],a[i]
            for k in range(i+1,h):
                if a[k][j]:
                    c=self.neg[self.mul[a[k][j]][self.inv[a[i][j]]]]
                    for t in range(j,w):
                        a[k][t]=self.add[a[k][t]][self.mul[c][a[i][t]]]
            i+=1
            if i==h: break
        return i


def kernel_test(F,p,d,s,t,rng,tries=80):
    m=p+t
    target=3*p + 2*t - int(d in {1,(-2)%p,(-pow(2,-1,p))%p} and s%F.l == 1)
    for attempt in range(1,tries+1):
        v=[[rng.randrange(F.q) for _ in range(3)] for z in range(m)]
        for z in range(p,m): v[z]=[1,0,0]
        K=[[0]*(3*m) for _ in range(3*m)]
        for r,c,b,sign in [(z,z,z,1) for z in range(m)]+[((z+1)%p,(z+1+d)%p,z,s) for z in range(p)]:
            for a,(i,j) in enumerate([(0,1),(0,2),(1,2)]):
                # e_i wedge e_j coefficient a_i u_j - a_j u_i.
                for k,coef in ((j,v[b][i]),(i,F.neg[v[b][j]])):
                    if sign<0: coef=F.neg[coef]
                    row,col=3*r+a,3*c+k
                    K[row][col]=F.add[K[row][col]][coef]
        rr=F.rank(K)
        assert rr<=target
        if rr==target: return rr
    raise ValueError((p,d,s,F.l,'generic witness not attained in sample'))


def ref_g(F,p,s,t,rng):
    # Work over the full integer input + 2QB, then use projective row scaling.
    h=p*p;m=h+t
    def index(i,j):return (i%p)*p+j%p
    triples={(z,z,z):1 for z in range(h)}
    triples.update({(index(i+1,j),index(i,j),index(i+1,j+1)):s
                  for i,j in product(range(p),repeat=2)})
    triples.update({(z,z,z):2 for z in range(h,m)})
    residue={}
    for x,y,z in product(range(m),repeat=3):
        orig=triples.get((x,y,z),0)
        lift=orig+2*F.l*((7*x+3*y+19*z+11*x*y+2*y*z)%9-4)
        if x>=h:
            assert lift%2==0
            lift//=2
        if lift%F.l:
            residue[x,y,z]=lift%F.l
    assert len(residue)==2*h+t
    def slices(f):
        S=[[0]*m for k in range(m)]
        for (x,y,z),a in residue.items():
            S[x][z]=F.add[S[x][z]][F.mul[a][f[y]]]
        return S
    def colors(n):
        for _ in range(100):
            v=[rng.randrange(F.q) for _ in range(n)]
            if all(v[i]!=v[i-1] for i in range(n)):return v
        raise ValueError('bad colors')
    b,c=colors(p),colors(p)
    for _ in range(1000):
        g=[rng.randrange(1,F.q) for i in range(p)]
        H=slices([g[i] for i,j in product(range(p),repeat=2)]+[1]*t)
        if F.rank(H)==m:break
    else:raise ValueError('bad invertible slice')
    B=slices([F.mul[g[i]][b[i]] for i,j in product(range(p),repeat=2)]+[0]*t)
    C=slices([F.mul[g[i]][c[j]] for i,j in product(range(p),repeat=2)]+[0]*t)
    # Koszul 3-slice matrix rank = 2m + normalized commutator rank for invertible H.
    Z=[[0]*m for _ in range(m)]
    K=[]
    for M1,M2,M3 in [(Z,H,B),([list(map(F.neg.__getitem__,row)) for row in H],Z,C),
                      ([list(map(F.neg.__getitem__,row)) for row in B],
                       [list(map(F.neg.__getitem__,row)) for row in C],Z)]:
        K.extend([a+b+c for a,b,c in zip(M1,M2,M3)])
    rank=F.rank(K)
    assert rank==2*m+h,(F.l,p,s,t,rank)
    return rank


def main():
    Fs=[Field(2,[1,1,0,0,1]),Field(3,[1,0,1]),Field(101,[0,1])]
    rng=Random(19261229)
    for F in Fs:
        values=[kernel_test(F,p,d,s,2,rng) for p in (3,5,7,11)
                for d in range(1,p-1) for s in (-1,1)]
        print('prime slope: field',F.q,'cases',len(values),'all generic ranks reproduced')
    for F in Fs:
        for s in (-1,1):
            r=ref_g(F,3,s,18,rng)
            print('nonprime slope: field',F.q,'p=3, sign',s,
                  'h=9,t=18: H rank=27, commutator rank=',r-54,'border lower=',(r+1)//2)

if __name__=='__main__':main()

