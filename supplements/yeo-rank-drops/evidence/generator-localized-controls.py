from fractions import Fraction
from itertools import combinations, product
from math import gcd
def det(A):
    n=len(A)
    if not n:return 1
    return sum((-1)**i*A[0][i]*det([r[:i]+r[i+1:] for r in A[1:]]) for i in range(n))
def val(n):
    assert n
    n=abs(n);return (n&-n).bit_length()-1
def smith(A):
    n=len(A);last=1;out=[]
    for k in range(1,n+1):
        g=0
        for I in combinations(range(n),k):
            for J in combinations(range(n),k):
                g=gcd(g,det([[A[i][j] for j in J] for i in I]))
        if not g:break
        assert g%last==0
        out.append(g//last);last=g
    return out
def matrix(chains,weights,root=0):
    n=sum(chains);A=[[root if i==j else 0 for j in range(n)] for i in range(n)]
    k=0;w=iter(weights)
    for l in chains:
        for i in range(k,k+l-1):A[i][i+1]=next(w)
        k+=l
    return A
def partitions(n,hi=None):
    if not n:yield [];return
    for i in range(min(n,hi or n),1-1,-1):
        for p in partitions(n-i,i):yield [i]+p
counts=[0,0,0]
for n in range(1,5):
 for lens in partitions(n):
  for w in product([1,2,4],repeat=n-len(lens)):
   for d in [2,4,8]:
    b=val(d)
    N=matrix(lens,w)
    C=[[N[i][j]+(d if i==j else 0) for j in range(n)] for i in range(n)]
    v=sorted(map(val,smith(C)),reverse=True)
    assert len(v)==n
    for m in range(1,max(lens)+1):
     # Quotient by ker N^(m-1) removes the first min(m-1,l) vectors of each chain.
     sublens=[max(0,l-m+1) for l in lens]
     # Nbar Smith invariants consist of retained weights; their valuations are sorted.
     subw=[];k=0
     for l in lens:
      subw.extend(w[k+min(l-1,m-1):k+l-1]);k+=l-1
     delta=sum(min(b,val(x)) for x in subw)
     assert sum(max(0,x-b*m) for x in v)<=b*sum(max(0,l-m) for l in lens)-delta
     counts[0]+=1
    for H in range(1,n+1):
     jeff=min(Fraction((m-1)*H+sum(max(0,l-m) for l in lens))-Fraction(sum(min(b,val(x)) for x in [ww for k,l in zip([sum(z-1 for z in lens[:i]) for i in range(len(lens))],lens) for ww in w[k+min(l-1,m-1):k+l-1]]),b) for m in range(1,max(lens)+1))
     assert sum(max(0,x-b) for x in v[:H])<=b*jeff
     counts[1]+=1
    for root in [1,2,4,8,12,-1,-2]:
     A=matrix(lens,w,root)
     C=[[A[i][j]+(d if i==j else 0) for j in range(n)] for i in range(n)]
     if not d+root:continue
     v=sorted(map(val,smith(C)),reverse=True)
     for H in range(1,n+1):
      M=sum(lens[:H]);t=val(d+root)
      assert sum(v[:H])<=M*t
      assert sum(min(b,x) for x in v[:H])<=M*val(root)
      counts[2]+=1
print(counts)
