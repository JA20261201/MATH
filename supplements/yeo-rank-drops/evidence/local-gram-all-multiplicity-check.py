from fractions import Fraction as F

# Exact interval logarithm by scaling to [1,2], 20 positive atanh terms and tail.
def atanh_ln(x):
    u=(x-1)/(x+1)
    lo=2*sum((u**(2*k+1)/F(2*k+1) for k in range(20)),F(0))
    hi=lo+2*u**41/(41*(1-u*u))
    return (lo,hi)
L2=atanh_ln(F(2))
def ln(x):
    k=0
    while x>2:
        x/=2; k+=1
    while x<1:
        x*=2; k-=1
    l,h=atanh_ln(x)
    return (l+k*(L2[0] if k>=0 else L2[1]),h+k*(L2[1] if k>=0 else L2[0]))
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def sub(a,b):return(a[0]-b[1],a[1]-b[0])
def mul(a,b):
    p=[x*y for x in a for y in b];return(min(p),max(p))
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def pt(x):return(F(x),F(x))
a0=add(div(pt(F(1,4)),L2),pt(F(1,4)))
c0=sub(a0,pt(F(1,2)))
G16=sub(sub(pt(14),L2),mul(c0,ln(F(15))))
Gprime=sub(sub(pt(1),mul(a0,pt(F(1,16)))),mul(c0,pt(F(1,15))))
budget=sub(sub(pt(14),G16),mul(a0,ln(F(4))))
tangent=sub(G16,mul(pt(15),Gprime))
assert G16[0]>13
assert Gprime[0]>F(95,100)
assert budget[1]<F(15,100)
assert tangent[1]<0
assert c0[0]>F(11,100) and div(c0,sub(pt(1),a0))[1]<F(1,3) and ln(F(3))[0]>1
t=F(251,375)
assert 1+t+t*t/2>F(15,8)
assert ln(F(16))[0]>2
print("Exact local-surplus scalar checks PASS")
