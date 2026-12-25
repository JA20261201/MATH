"""Small checks by enumerating every lift, without using Smith normal form."""
from itertools import product

def fibers(M,s):
    z=1<<s
    d={}
    for a,b in product(range(2*z),repeat=2):
        if all((p*a+q*b)%z==0 for p,q in M):
            d.setdefault((a%2,b%2),[]).append((a,b))
    return d

def check(a,b,c,d,s):
    M=((a,b),(c,d)); T=((a,c),(b,d)); z=1<<s
    K=fibers(M,s); L=fibers(T,s)
    B={}
    for x,X in K.items():
        for y,Y in L.items():
            values={((i*(a*u+b*v)+j*(c*u+d*v))//z)%2
                    for u,v in X for i,j in Y}
            assert len(values)==1
            B[y,x]=values.pop()
    rk={x for x in K if not any(B[y,x] for y in L)}
    lk={y for y in L if not any(B[y,x] for x in K)}
    assert rk==fibers(M,s+1).keys() and lk==fibers(T,s+1).keys()
    alt=M==T and all(not B[x,x] for x in K)
    rank=(len(K)//len(rk)).bit_length()-1
    if alt: assert rank%2==0
    return int(alt),rank

for s,A in [(1,range(4)),(2,(-4,0,4))]:
    results=[check(*entries,s) for entries in product(A,repeat=4)]
    print(f's={s}; matrices={len(results)}; alternating={sum(x for x,r in results)}; ranks={[sum(r==i for x,r in results) for i in range(3)]}')
