from itertools import product
from fractions import Fraction
from math import gcd

def vp(v,p):
    if v==0: return 10**6
    k=0
    while v%p==0: v//=p;k+=1
    return k

def square_nonzero_qp(v,p):
    v=Fraction(v)
    if not v: return False
    exponent=vp(v.numerator,p)-vp(v.denominator,p)
    if exponent%2: return False
    a=v.numerator//p**vp(v.numerator,p)
    b=v.denominator//p**vp(v.denominator,p)
    if p==2:return a*pow(b,-1,8)%8==1
    return pow(a*pow(b,-1,p)%p,(p-1)//2,p)==1

def iscongruent(x,y,q):
    z=Fraction(x)-y
    return gcd(z.denominator,q)==1 and z.numerator%q==0

def test(p,m):
    q=p**m; squares={a*a%q:a for a in range(q)}; good=bad=explicit=0
    for b,c,d in product(range(q),repeat=3):
        if b%p==c%p==d%p==0:continue
        delta=d*d+4*b*c
        if p!=2:
            ok=delta%q in squares
            if ok and delta%q==0:
                r=q
                if b%p:
                    c1=Fraction(r*r-d*d,4*b); assert iscongruent(c1,c,q); delta1=Fraction(d*d)+4*b*c1
                else:
                    assert c%p; b1=Fraction(r*r-d*d,4*c);assert iscongruent(b1,b,q);delta1=Fraction(d*d)+4*b1*c
                assert delta1==r*r;explicit+=1
            elif ok:assert square_nonzero_qp(delta,p)
            else:
                assert not square_nonzero_qp(delta,p)
        elif d%2:
            ok=(b*c)%2==0
            assert ok==square_nonzero_qp(delta,p)
        else:
            f=(d//2)**2+b*c;ok=f%q in squares
            if m==1:assert ok
            if ok:
                r=squares[f%q] or q
                if b%2:
                    c1=Fraction(r*r-(d//2)**2,b);assert iscongruent(c1,c,q);f1=Fraction((d//2)**2)+b*c1
                else:
                    assert c%2;b1=Fraction(r*r-(d//2)**2,c);assert iscongruent(b1,b,q);f1=Fraction((d//2)**2)+c*b1
                assert f1==r*r;explicit+=1
            else:
                assert not square_nonzero_qp(delta,p)
        if ok:good+=1
        else:bad+=1
    assert good+bad==q**3-(q//p)**3
    print(p,m,good,bad,explicit)

for p,m in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(5,1),(5,2),(7,1)]:test(p,m)
# Exact 3-product upper identity, all signed small coefficients.
for s,t,u,v,tau,det in product(range(-2,3),repeat=6):
    A=s*u;B=t*v;C=(s+t)*(u+v)
    assert (A-det*B,C-A+(tau-1)*B)==(s*u-det*t*v,t*u+(s+tau*t)*v)
print('all rational product identities verified')
