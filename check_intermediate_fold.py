"""Exact ordinary-CP verification for the intermediate-precision five-word fold.

The coordinate convention uses the full OA (s,j,s+j,2s+j) over F_3.
The rational factorization itself is expanded over every one of the 81 cells.
This finite replay complements the written general proof; it is not a proof
of global optimality or of the universal quantifiers in that proof.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Verification requires Python without -O/-OO; assertions are disabled.")

WORDS = list(product(range(3), repeat=4))
CODE = {(s, j, (s+j)%3, (2*s+j)%3) for s,j in product(range(3), repeat=2)}
OLD = {(0, t, t, t) for t in (0,1)}
NEW = {(1, t, (t+1)%3, (t+2)%3) for t in range(3)}
assert OLD | NEW <= CODE
for i,j in __import__('itertools').combinations(range(4),2):
    assert len({(w[i],w[j]) for w in CODE}) == len(CODE)

def delta(a):
    return tuple(int(i==a) for i in range(3))

def check(d, Q, W):
    M = d*Q
    assert W[0][0]*W[1][1]-W[0][1]*W[1][0] == M
    pivot = next((i,j) for i,j in product(range(2),repeat=2)
                 if __import__('math').gcd(W[i][j],M)==1)
    row,col = pivot
    v = tuple(W[i][col] for i in range(2))+(0,)
    other = W[row][1-col]*pow(W[row][col],-1,M)%M
    assert other != 0
    weights = (1,other) if col==0 else (other,1)
    assert all((v[i]*weights[j]-W[i][j])%M==0 for i,j in product(range(2),repeat=2))
    A,B = weights
    x = F(A,B)
    e0,e1,e2 = map(delta,range(3))
    H = ((e0,e1,(-x*x,-x,1)),
         (e1,(-x,-x*x,1),e0),
         ((1,1,0),(1,x,0),(x,1,0)),
         ((-1,-1,1),e0,e1))
    terms = [(tuple(B*i for i in v),)+f for f in H]
    terms += [(tuple(d*i for i in delta(w[0])),)+tuple(delta(i) for i in w[1:])
              for w in sorted(CODE-OLD-NEW)]
    assert len(terms)==8
    residual = {}
    for layer,j,k,l in OLD|NEW:
        for i in range(2):
            residual[i,j,k,l] = W[i][layer]-d*int(i==layer)
    for w in WORDS:
        value = sum(__import__('math').prod(vv[i] for vv,i in zip(term,w)) for term in terms)
        assert value.denominator==1
        assert (int(value)-d*int(w in CODE)-residual.get(w,0))%M==0
    E=sum(r*r for r in residual.values())
    assert E == 2*((W[0][0]-d)**2+W[1][0]**2)+3*(W[0][1]**2+(W[1][1]-d)**2)
    assert E<d*d
    return E

def general(d):
    t=(d+3)%6-3
    assert -3<=t<=2 and (d-t)%6==0
    W=((3*(d+t)//2,1),(-2*t*t,4*(d-t)//3))
    E=check(d,2*d,W)
    assert 6*E==5*d*d+2*d*t+59*t*t+48*t**4+18
    return E

def dyadic(b):
    d=2**b; s=d//16
    W= ((23,2),(-3,22)) if b==4 else ((50,1),(2,41)) if b==5 else ((23*s,2*s),(-3*s+23,22*s+2))
    return check(d,2*d,W)

if __name__=='__main__':
    assert [dyadic(b) for b in (4,5,6)]==[236,902,4030]
    for b in range(4,65): dyadic(b)
    for d in range(71,401): general(d)
    for m in range(1,31): assert general(6*m)==30*m*m+3
    print('Verified 61 dyadic, 330 consecutive and 30 divisible-by-six denominators; 81 cells and 8 actual product terms in each case.')
