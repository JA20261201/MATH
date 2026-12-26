"""Exact regression tests, not an all-parameter proof or global optimum checker."""
from itertools import product
from fractions import Fraction

W = [(1,0), (0,1), (-1,-1)]
def require(test, msg):
    if not test:
        raise ValueError(msg)

def check(d, hpower=3):
    E=0
    for f,i,j,k in product(range(3), repeat=4):
        D=i==j==k
        U=j==(i+1)%3 and k==(i+2)%3
        C=j==(i+2)%3 and k==(i+1)%3
        sc=d**sum(t==0 for t in (i,j,k))
        x=(d,1,0)[f]
        y=(-d,-1,1)[f]
        z=[sum(x*sc*W[l*(i+j+k)%3][q] for l in range(3))+(3*d*y if C and q==0 else 0) for q in range(2)]
        T=int((f==0 and D) or (f==1 and U) or (f==2 and C))
        R=1 if f==1 and D and i!=0 else -d if f==0 and D and i==0 else 0
        L=d**(hpower-1) if f==0 and D and i==0 else d**(hpower-2) if f==1 and D and i==0 else int(f==0 and U)
        require(z == [3*(d*T+R+d*d*L),0], 'scaled lift identity fails')
        E+=R*R
    require(E==d*d+2, 'energy fails')

def rank(A):
    X=[list(map(Fraction,row)) for row in A]
    r=0
    for j in range(len(X[0])):
        p=next((i for i in range(r,len(X)) if X[i][j]), None)
        if p is None: continue
        X[p],X[r]=X[r],X[p]
        t=X[r][j]
        X[r]=[v/t for v in X[r]]
        for i in range(r+1,len(X)):
            t=X[i][j]
            X[i]=[v-t*w for v,w in zip(X[i],X[r])]
        r+=1
    return r

patterns=[([(0,3),(0,4),(1,5),(2,6)],[(3,0,0),(5,1,2),(6,2,3)],3),
          ([(0,4),(1,5),(2,6),(3,7)],[(4,0,0),(5,1,1),(6,2,2),(7,3,3)],4),
          ([(0,0),(1,4),(2,5),(3,6)],[(4,1,1),(5,2,2),(6,3,3)],3),
          ([(0,1),(1,2),(3,5),(4,6)],[(1,0,0),(5,3,2),(6,4,3)],3)]
def matrix(d,edges,reverse,s):
    M=[[d*int(i==j) for j in range(9)] for i in range(9)]
    for (i,j),v in zip(edges,s): M[i][j]+=v
    for i,j,k in reverse: M[i][j]+=d*d*s[k]
    return M

if __name__=='__main__':
    for d in (2,3,4,5,6,7,8,16,100): check(d)
    try: check(2,2)
    except ValueError: pass
    else: raise ValueError('altered lift incorrectly accepted')
    n=0
    for d,s,(edges,rev,loss) in product((2,3,9,16),product((-1,1),repeat=4),patterns):
        require(rank(matrix(d,edges,rev,s))==9-loss,'wrong cut rank')
        n+=1
    require(rank(matrix(2,patterns[0][0],[],(1,1,1,1)))==9,'negative control fails')
    print(f'Matched third-loss upper: 9 exact tensor reconstructions, {n} signed cut cases and negative controls passed.')
