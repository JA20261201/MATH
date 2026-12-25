"""Independent scalar audit of pure-five. Exact certificate checks; floats select trial bounds only."""
from fractions import Fraction as F
from math import floor, exp, log, sqrt, ceil
from functools import lru_cache
S=10**11
# Reciprocal-log Taylor, with exact rational geometric tail and directed quantization.
@lru_cache(None)
def logbox(v):
    v=F(v)
    if v<1:
        lo,hi=logbox(1/v)
        return -hi,-lo
    if v==1:return F(0),F(0)
    k=0
    while v>2:k+=1;v/=2
    y=1-1/v
    # 50 terms of sum y^i/i. Geometric remainder <=y^51/(51*(1-y)).
    powy=y; total=F(0)
    for i in range(1,51):
        total+=powy/i
        powy*=y
    lo=F(floor(total*S),S);hi=F(ceil((total+powy/(51*(1-y)))*S),S)
    if k:
        a,b=logbox(F(2))
        return lo+k*a,hi+k*b
    return lo,hi

barriers=[(F('13.144298219'),F('.579930')),(F('13.184094164'),F('.548958')),(F('13.23645'),F('.4591'))]
def wmin(G):
    return max(5*a+b*logbox(G)[0] for a,b in barriers)
def available(w,G):
    a,b=barriers[0]
    return w-5*a-b*logbox(G)[0]
def candidates():
    assert wmin(4**11)>74
    coarse=[]; refined=[]
    for c in range(7):
        for w in range(75):
            for L in range(11):
                if w < wmin((c+1)**2 *4**L) or L<2*w-138: continue
                for j in range(1,6+L+c):
                    if w>74-max(0,c-j) or L<max(5+j-c,10-2*c+j): continue
                    coarse.append((c,j,w,L))
                    if L>=10-2*c+j+1: refined.append((c,j,w,L))
    assert max(v[1] for v in coarse)==3 and len(refined)==7
    assert [v for v in refined if v[1]==1 and sum((v[0],v[2]))!=75]==[]
    print('low c:', sorted(refined))
    assert sorted((w,L) for c,j,w,L in refined if j>=2)==[(69,1),(70,2),(70,2)]
    assert wmin(324)>69 and wmin(1600)>70
    assert wmin(64)>68
    for w in range(71,75): assert wmin(64*4**(2*w-138))>w
    assert wmin(289)>69
    assert available(70,784)<F('.42') and available(69,196)<F('.42')
    assert available(69,64)<F('.87')
fac=[('.579930',1,0),('.031700',1,-1),('.030985',2,-1),('.013106',3,-2),('.001236',5,-3)]
def flow(y):
    return y-1-sum(F(a)*logbox(i*y+j)[1] for a,i,j in fac)
def fp(y):
    return 1-sum(F(a)*i/(i*y+j) for a,i,j in fac)
def approx(y): return y-1-sum(float(a)*log(i*y+j) for a,i,j in fac)
def ranges(B,J):
    N=int(100*B)
    assert fp(F(16))>F('.95')
    margins=[]
    for i in range(N):
        l=F(i,100);u=l+F(1,100); cap=B-l
        delta=F(ceil(10000*sqrt(float(u/F('.95'))))+1,10000)
        assert F('.95')*delta**2>=u
        a=1.1;b=4.
        for _ in range(40):
            x=(a+b)/2
            if approx(x)>float(cap): b=x
            else:a=x
        mu=max(1.0001,min(exp(float(cap)/.6),b))
        lam=F(ceil(10000*mu)+1,10000)
        assert F('.60')*logbox(lam)[0]>cap or (fp(lam)>0 and flow(lam)>cap)
        bsq=lam*(1+delta**2/(16-lam))
        beta=F(ceil(sqrt(float(bsq))*10000)+1,10000)
        assert lam<16 and beta**2>=bsq
        det=(J-4)*(J-delta**2-beta**2-3*beta)-(5*delta/2)**2
        assert det>0
        margins.append(det)
    print('strict angle bound',J,';',N,'independent bins; min determinant >',float(min(margins))-1e-8)
def partitions(n,least=1):
    if n==0:yield [];return
    for i in range(least,n+1):
        for rest in partitions(n-i,i):yield [i]+rest
def charts():
    # Counts independent row pairs, and classifies all possible classes from the 16-budget.
    opts=[]
    for c in range(7,16):
        for p in partitions(c):
            if len(p)<2:continue
            ip=sum(a*b for i,a in enumerate(p) for b in p[i+1:])
            if 1+c+ip<=16:opts.append((c,tuple(p),1+c+ip))
    assert opts==[(7,(1,6),14),(8,(1,7),16)],opts
    assert (7+1)*2-6>8
    print('chart candidates of rank >=2:',opts)
if __name__=='__main__':
    candidates();ranges(F('.42'),7);ranges(F('.87'),8);charts()
