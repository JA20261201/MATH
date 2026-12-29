"""Uniform odd-prime and deeper 2-adic exclusions with no sign enumeration.
Each mod-16 shape consists of disjoint components. At any odd prime with
d a unit, an acyclic directed support without loops stays invertible,
a singleton with a loop can lose at most one rank, and a two-by-two
block with a unit off-diagonal entry can lose at most one rank.
For the same acyclic blocks of size n, determinant is d**n; if v2(d)=1,
local rank loss modulo32 is at most floor(n/5). Loop singletons and
2x2 blocks with odd off-diagonal can each lose at most one.
"""
from pathlib import Path
import sys
def check(e):
 roots=list(range(9))
 def root(i):
    while roots[i]!=i:i=roots[i]
    return i
 for i,j,w in e:roots[root(i)]=root(j)
 loss=0;loss32=0;table=[]
 for r in set(root(i) for i in range(9)):
    V={i for i in range(9) if root(i)==r}
    E=[(i,j,w) for i,j,w in e if i in V];L=-1
    # Check DAG by deleting zero-indegree vertices. Loop implies cycle.
    U=V.copy()
    while U:
        zero={i for i in U if all(y!=i or x not in U for x,y,w in E)}
        if not zero:break
        U-=zero
    if not U:L,L32=0,len(V)//5
    elif len(V)==1:L,L32=1,1
    elif len(V)==2 and any(i!=j and w==1 for i,j,w in E):L,L32=1,1
    assert L>=0
    table.append((len(V),L,L32));loss+=L;loss32+=L32
 assert loss<=2 and loss32<=2
 return (loss,loss32),sorted(table)
if __name__=='__main__':
 for line in Path(sys.argv[1] if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'recovery-mixed'/'exact'/'forms.txt').read_text().splitlines():
    _,d,E,*r=line.split()
    e=[(int(z)//18,int(z)//2%9,int(z)%2+1) for z in r]
    print('d0',d,'E',E,'odd-prime / mod32 loss bounds',check(e))
