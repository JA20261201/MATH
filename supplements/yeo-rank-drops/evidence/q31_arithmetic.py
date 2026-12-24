from fractions import Fraction as F
# Exact scalar certificates for the written q=31 proof.
S=10**6
for L,cap in [(4,29),(8,16)]:
    count=0; best=F(0)
    for r in range(2,31):
        for m in range(1,r):
            if L==8 and m==1:continue # eigenvalue modulus >=8 exceeds energy
            lo,hi=S,L*L*S+1
            while hi-lo>1:
                mid=(hi+lo)//2
                if mid**m <= (L*L)*S**m:lo=mid
                else:hi=mid
            assert lo**m <= (L*L)*S**m < (lo+1)**m
            a=F(lo,S)
            numerator=r+1-m*a
            if numerator<=0:continue
            bound=16*L*L*(numerator/(r-m))**(r-m)
            assert bound<cap
            count+=1
            best=max(best,bound)
    upper=(1000*best.numerator+best.denominator-1)//best.denominator
    print('norm threshold',L,'positive residual budget cases',count,'rounded-up bound /1000',upper,'<',cap)
# Integer comparisons for determinant, unit-orbit and trace bounds.
assert 575**31 < 144*496**31
assert 21**11 < 32*16**11
# Reference vector used to prove X<20.
for m in range(2,15):
    assert 20**m * 11**(30-m) < m**m * (30-m)**(30-m)
    assert (16*m+44)**m < 16*(16*m)**m
# ln(2)>11/16 from atanh series: 2(1/3 + 1/(3^3*3))=56/81.
assert F(56,81)>F(11,16)
print('determinant ratio, orbit, trace, and Gram reference certificates PASS')
