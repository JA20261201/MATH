"""Enumerate integer minors to certify failure of rounded-tail block subadditivity."""
from itertools import combinations, permutations
from math import gcd
from functools import reduce

C1=[[1,0],[-1,4]]
C2=[[4,-8],[0,16]]
C=[[1,0,1,0],[-1,4,0,0],[0,0,4,-8],[0,0,0,16]]

def det(M):
    n=len(M)
    out=0
    for p in permutations(range(n)):
        product=1
        for i,j in enumerate(p):
            product*=M[i][j]
        sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        out+=sign*product
    return out

def minors(M,k):
    n=len(M)
    return [[det([[M[i][j] for j in J] for i in I])
             for J in combinations(range(n),k)] for I in combinations(range(n),k)]

def smith(M):
    divisors=[1]
    for k in range(1,len(M)+1):
        divisors.append(reduce(gcd,(abs(x) for row in minors(M,k) for x in row)))
    assert all(divisors)
    return tuple(divisors[i+1]//divisors[i] for i in range(len(M)))

def v2(x):
    assert x>0
    return (x & -x).bit_length()-1

def rounded(factors):
    return sum(max(0,(v2(x)-1)//2) for x in factors)

assert minors(C,3)==[[16,-32,-8,32],[0,64,16,-64],[0,0,64,0],[0,0,-64,256]]
f1,f2,f=smith(C1),smith(C2),smith(C)
assert f1==(1,4) and f2==(4,16) and f==(1,1,8,32)
assert (rounded(f1),rounded(f2),rounded(f))==(0,1,3)
assert rounded(f)-rounded(f1)-rounded(f2)>1
print('Exact Smith factors:',f1,f2,f)
print('Rounded tail gain:',rounded(f)-rounded(f1)-rounded(f2),'with off-diagonal energy 1: PASS')
