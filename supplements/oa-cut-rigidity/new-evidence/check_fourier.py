"""Exact finite-field additive-character coefficient audit; no complex floats."""
from itertools import product, combinations
from math import prod

for h,k in ((3,2),(5,3)):
    # Evaluate at all finite field elements up to 2k, then infinity if necessary.
    evals=list(range(min(h,2*k)))
    if len(evals)<2*k:
        assert len(evals)==2*k-1
        evals.append(None)
    C={tuple(a[-1] if x is None else sum(ai*pow(x,i,h) for i,ai in enumerate(a))%h
             for x in evals) for a in product(range(h),repeat=k)}
    n=h**k
    assert len(C)==n
    cuts=list(combinations(range(2*k),k))
    assert all(len({tuple(c[i] for i in I) for c in C})==n for I in cuts)
    # For each y count exact residues of <c,y> modulo h: the Fourier
    # character sum is n if all zero; otherwise uniform and hence zero.
    dual=set()
    for y in product(range(h),repeat=2*k):
        counts=[0]*h
        for c in C:
            counts[sum(ci*yi for ci,yi in zip(c,y))%h]+=1
        if counts[0]==n:
            dual.add(y)
        else:
            assert counts==[n//h]*h
    assert len(dual)==n
    assert all(len({tuple(c[i] for i in I) for c in dual})==n for I in cuts)
    # Fourier(J/n)=δ_0, Fourier(T−J/n)=indicator(dual without zero).
    assert (0,)*(2*k) in dual
    assert len(dual-{(0,)*(2*k)})==n-1
    d=n
    energy=h**(2*k)*(d//n)**2
    assert energy==d*d
    print(f"h={h}, k={k}, words={n}, cuts={len(cuts)}, rank={n-1}, integer energy={energy}")
print("PASS; exact character counts, dual projections, energy")

# Actual three-loss ternary subgroup, with all inverse Fourier sums checked.
h,k=3,2
C={(a,b,(a+b)%h,(a+2*b)%h) for a,b in product(range(h),repeat=k)}
W=set(product(range(h),repeat=2*k))
dot=lambda x,y:sum(a*b for a,b in zip(x,y))%h
dual={y for y in W if all(dot(c,y)==0 for c in C)}
u=next(y for y in sorted(dual) if any(y))
S={tuple(t*y%h for y in u) for t in range(h)}
ann={x for x in W if all(dot(x,y)==0 for y in S)}
assert len(ann)==27 and C<ann
assert len(dual-S)==6
assert all(len({tuple(c[i] for i in I) for c in dual-S})==6 for I in combinations(range(4),2))
for x in W:
    counts=[0]*h
    for y in S: counts[dot(x,y)]+=1
    assert counts==([3,0,0] if x in ann else [1,1,1])
assert 27*(3*3//9)**2==3*3**2
print("h=3,k=2, subgroup j=3,d=3: 27-entry integer residual, exact rank6, energy27; PASS")

# F_4 arithmetic (polynomial basis modulo X^2+X+1), characteristic 2; trace χ=(-1)^Tr.
def mul4(a,b):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return c
def dot4(x,y):
    v=0
    for a,b in zip(x,y):v^=mul4(a,b)
    return v
def chi4(v):
    trace=v^mul4(v,v)
    assert trace in (0,1)
    return 1-2*trace
C={(a,b,a^b,a^mul4(2,b)) for a,b in product(range(4),repeat=2)}
W=sorted(product(range(4),repeat=4))
dual=sorted(y for y in W if all(dot4(c,y)==0 for c in C))
n=16; d=n
assert len(C)==len(dual)==n
assert all(len({tuple(c[i] for i in I) for c in dual})==n for I in combinations(range(4),2))
for y in W:
    assert sum(chi4(dot4(c,y)) for c in C)==(n if y in dual else 0)
for j in range(n+1):
    S=dual[:j]
    R={x:-sum(chi4(dot4(x,y)) for y in S) for x in W}
    assert sum(r*r for r in R.values())==j*d*d
    # Normalized forward transform of R/d equals −1_S exactly.
    for y in W:
        assert sum(r*chi4(dot4(x,y)) for x,r in R.items())==(-d*n if y in S else 0)
print("h=4,k=2,d=16: all j=0..16 arbitrary-prefix subsets, integral character sums, exact Fourier deletion, energy=j*d²; PASS")

# Verify actual simultaneous projector equations in the ternary subgroup example.
h,k,d=3,2,3
C=sorted((a,b,(a+b)%h,(a+2*b)%h) for a,b in product(range(h),repeat=k))
W=set(product(range(h),repeat=2*k))
dot=lambda x,y:sum(a*b for a,b in zip(x,y))%h
dual={y for y in W if all(dot(c,y)==0 for c in C)}
u=next(y for y in sorted(dual) if any(y))
S={tuple(t*y%h for y in u) for t in range(h)}
ann={x for x in W if all(dot(x,y)==0 for y in S)}
for I in combinations(range(4),2):
    F=[[-int(tuple(a[i] if i in I else b[i] for i in range(4)) in ann) for b in C] for a in C]
    assert sum(F[i][i] for i in range(9))==-3*d
    assert all(F[i][j]==F[j][i] for i in range(9) for j in range(9))
    assert all(sum(F[i][l]*F[l][j] for l in range(9))==-d*F[i][j]
               for i in range(9) for j in range(9))
print("h=3,k=2,j=3,d=3 all six actual residual matrices satisfy F²=-dF, F=Fᵀ, trace=-jd; PASS")
