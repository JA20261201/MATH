"""Exact rational comparisons for new two/five-factor cost transfers; Python 3 stdlib."""
from fractions import Fraction as Q
def log(x):
    assert x>0
    def unit(v):
        t=(v-1)/(v+1); t2=t*t; power=t; acc=0
        for j in range(25): acc+=2*power/(2*j+1);power*=t2
        return acc, acc+2*power/(51*(1-t2))
    a=0
    while x<1:x*=2;a-=1
    while x>=2:x/=2;a+=1
    lo,hi=unit(x); l2,h2=unit(Q(2))
    return lo+a*(l2 if a>=0 else h2),hi+a*(h2 if a>=0 else l2)
mid=[(579930,1,0),(31700,1,-1),(30985,2,-1),(13106,3,-2),(1236,5,-3)]
two=[(680000,1,0),(60000,1,-1)]
a=Q(1595,1000); kl=Q(835,1000)
b_up=a-1-a*log(a)[0]
for label,rows,ds in [('mid',mid,[(60,902),(64,902)]),('two',two,[(20,900),(115,893)])]:
    rows=[(Q(w,10**6),l,r) for w,l,r in rows]
    der=lambda x:1-sum(w*l/(l*x+r) for w,l,r in rows)
    for dp,charge in ds:
        d=Q(dp,1000)
        for slope,off in [(Q(54,100)+d,0),(kl+d,b_up)]:
            prime=lambda x:der(x)-slope/x
            l,u=Q(10001,10000),Q(4)
            assert prime(l)<0<prime(u)
            while u-l>Q(1,10**8):
                m=(l+u)/2
                if prime(m)>0:u=m
                else:l=m
            lb=l-1-sum(w*log(A*u+B)[1] for w,A,B in rows)-slope*log(u)[1]-off
            assert lb>0
            print(label,dp,'slope',slope,'minimum >=',int(lb*10**8),'/ 1e8')
        direct=der(Q(16))-(Q(54,100)+d)/16
        tang=der(Q(16))-(kl+d)/16
        assert tang>Q(charge,1000)
        print('direct, angular slopes >',int(direct*10**6),int(tang*10**6),'/ 1e6')
