"""Second verifier of selected minors: independent pencil indexing and Bareiss determinant."""
import json
from pathlib import Path
from fractions import Fraction as F
from itertools import product
cases=json.loads(Path('nine_minors.json').read_text())
def build(R,h):
    cols=[]; rest=[j for j in range(4) if j!=h]
    for k in range(3):
        for f,a,d in product(range(3),repeat=3):
            c=[0]*54
            for z in product(range(3),repeat=3):
                if z[k]!=f:continue
                obs=list(z);obs[k]=d;y=[0]*4;y[h]=a
                for s,v in zip(rest,obs):y[s]=v
                val=R.get(sum(t*3**(3-i) for i,t in enumerate(y)),0)
                u=sum(t*3**(2-i) for i,t in enumerate(z))
                if k<2:c[27*k+u]=val
                if k>0:c[27*(k-1)+u]=-val
            cols.append(c)
    return list(map(list,zip(*cols)))
def bareiss(B, square=False):
    A=[r[:] for r in B];sg=1;den=1;r=0
    for j in range(len(A[0])):
        ix=next((t for t in range(r,len(A)) if A[t][j]),None)
        if ix is None:continue
        if ix!=r:A[ix],A[r]=A[r],A[ix];sg=-sg
        p=A[r][j]
        for i in range(r+1,len(A)):
            for k in range(j+1,len(A[0])):
                u=p*A[i][k]-A[i][j]*A[r][k]
                assert u%den==0
                A[i][k]=u//den
            A[i][j]=0
        den=p;r+=1
    return ((sg*den if r==len(A) else 0) if square else r)
T={27*a+9*b+3*((a+b)%3)+(a+2*b)%3:1 for a,b in product(range(3),repeat=2)}
N=2**110
for ci,c in enumerate(cases,1):
    R={int(i):v for i,v in c['R'].items()}
    for w in c['cert']:
        K=build(R,w['h']);L=build(T,w['h'])
        A=[[K[i][j] for j in w['J']] for i in w['I']]
        B=[[L[i][j] for j in w['J']] for i in w['I']]
        r=bareiss(A)
        assert r==w['s']
        D=bareiss([[x+N*y for x,y in zip(a,b)] for a,b in zip(A,B)],True); h=41-r
        assert (D%(N**(h+1))) == ((w['a']*(N**h))%(N**(h+1)))
        # Each column of the pencil for R and T has norm at most sqrt(18) and sqrt(2), respectively.
        # All minors' t^h coefficients are bounded using the binomial expansion by
        # (sqrt(18)+sqrt(2))^41 = (4sqrt(2))^41 < 2^103 < N/2.
        assert max(sum(K[i][j]**2 for i in range(54)) for j in range(81))<=18
        assert max(sum(L[i][j]**2 for i in range(54)) for j in range(81))<=2
        print(ci,r,w['a'], 'checked exact determinant and coefficient',flush=True)
