from fractions import Fraction as Q
def ln(x):
    # x rational >=1, exact enclosing log after atanh / binary reduction
    x=Q(x); k=0
    while x>=2: x/=2; k+=1
    def at(x):
        t=(x-1)/(x+1); assert 0<=t<=Q(1,3)
        s=2*sum(t**(2*i+1)/(2*i+1) for i in range(40))
        return s,s+2*t**81/81/(1-t*t)
    l,h=at(x); a,b=at(Q(2)); return l+k*a,h+k*b
G=[(Q(4591,10000),16,Q(1)),(Q(247,10000),15,Q(1)),(Q(874,10000),31,Q(2)),(Q(113,10000),47,Q(3)),(Q(113,10000),1201,Q(155))]
f16=15-sum(a*ln(x)[1] for a,x,_ in G)
fp=1-sum(a*dx/x for a,x,dx in G)
assert f16>Q(1323645,100000)
assert fp-Q(54,100)/16>Q(92,100)
assert fp-Q(424,100)/16>Q(69,100)
assert 4-Q(76,100)*ln(5)[1]>Q(277,100)
print("F16>",float(f16),"F'(16)=",fp,"direct .92 slope",float(fp-Q(54,100)/16),"orbit .69 slope",float(fp-Q(424,100)/16))
for r in range(47,51):
    P=16**4*Q(47,r)**r
    L=0
    while 4**(L+1)<=P:L+=1
    assert L==8-(r-47)
    w=107-r; print('r,Lmax,cmin',r,L,(15-L)//2)
    for l in range(6,L+1):
        B=w-4*f16-Q(4591,10000)*2*l*ln(2)[0]
        if r==48:
            et=(B-Q(108,100)*2*ln(2)[0])/(47*Q(92,100))
            print('   L',l,'B <',float(B),'eta <',float(et))
print('exact rational comparisons passed')
