from fractions import Fraction as F
A, B, D = 10591534669, 41992313600, 15823069338
assert 263760644077 - 16 * D == A
assert (2*B + D, B-A) == (99807696538, 31400778931)
rate = 16 - F(B-A, 2*B+D)
assert rate > F(1568538,100000)
def ceilfrac(n,d):
    return -((-n)//d)
gates = [ceilfrac((2*B+D)*k+B, B-A) for k in range(1,11)]
assert gates == [5,8,11,15,18,21,24,27,30,34]
res=[]
for g in range(3):
    for h in range(g,24):
        for m in range(h-g+1):
            S=h-g-m
            for L in range(m+1):
                for delta in range(1,18):
                    if 2*delta+L < m and D*delta <= B*g-A*h:
                        assert (2*B+D)*delta <= (B-A)*h-B*(S+L+1)
                        res.append((g,h,m,delta))
assert 2*B-7*A < D and 4*A > B
assert {(g,h,k) for g,h,m,k in res} == {(2,5,1),(2,6,1)}
print("integer envelope:",2*B+D,B-A,B)
print("strict rational energy floor:",rate,"> 15.68538")
print("first high counts allowing deficits 1 through 10:",*gates)
print("geometric-nullity <= 2 candidate (g,h,deficit):",sorted({(g,h,k) for g,h,m,k in res}))
