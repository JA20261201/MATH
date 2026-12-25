# All-base first-excess joint comparison

JA20261201 and GPT · 25 December 2026 · Independently audited written proof; not peer reviewed.

This is a valid extension of the [strong entropy–Gram–group comparison](Joint-Support-Orbit-Q33.md). For every dyadic d=2^b≥8, let D=d², q=bD+1, δ=1/b, u_0=D+δ, T=(5/2)D/ln D, D0=D+d−1, α=ln(1+1/d)/ln d, W=.6051, and C=.0874 ln2+.0113 ln3+.0113 ln5<.1. Use the published five-factor f0, φ(v)=max(.54v,exp(v)−1−.76v), and S(D)=f0(D). Then at this q,
 E−Dh ≥ [(1+δ+(1−α)Tδ/2)h−(u_0−(d+1)α)g] / [1+(1−α)T/2].
It is enough for strict E>Dh to have h>0 and h>R_d g, with R_d=(u_0−(d+1)α)/[1+δ+(1−α)Tδ/2]. Equality h=R_d g only gives the weak inequality. This is a geometric-nullity criterion allowing arbitrarily defective −d; it does not assert the unrestricted ideal or first-excess theorem.

Here are the uniform checks permitting the proof of the [d=4 note](Joint-Support-Orbit-Q33.md) to be reused, rather than presuming the numerical d4 constants still hold. The entropy coefficient is
(T+2)*.4591*ln D0/(D0−1) > 2.5*.4591*d/(d+1) ≥ 2.5*.4591*8/9 > 1.
Thus T w+2e−v ≥ Σ H(x_j) for an active rectangular block, with H=(T+2)f0−2(x−D0)_+ as before. The new tangent L is the tangent of (T+2)f0(exp t) at t=ln D; its slope is bounded between (T+2)(D−W D/(D−1)) and (T+2)(D−W). Its intercept is negative since W D/(D−1)<1, lnD>1 and S(D)≤D−1. At x>D0 the second log-coordinate derivative stays positive because the exponential coefficient is T, and the lower derivative immediately after D0 minus the upper tangent slope is
T(d−1)−2D−(T+2)W/(D0−1)>0.
Indeed (d−1)/ln D=(d−1)/(2ln d) increases for d>1, and at d8 exceeds 7/4.2, so T(d−1)>4D; the final term is at most W(5/8+2/64)<1. In this argument lnD≥ln64>4 and ln64<4.2.

The tail domination H≥T φ follows as previously: T≥(5/2)*64/4.2>38 since D/lnD increases; the coefficient .76T−(T+2)W is positive, and 2(D0−1)−.1(T+2)>0 because T+2<(5/8)D+2. Also x−1≥1.3ln x for x≥D0≥64 by derivative and checking 64, so φ is radial there. Thus Ψ(t)=max(Tφ(t),L(t)) is a convex nondecreasing envelope with Ψ(0)=0 and H(x)≥Ψ(ln^+ x).

Main value check: S(D)≥D−1−W ln D−C. Consequently
((T+2)S(D)−T(u_0−1))/D
 ≥ 2−(5/2)W−(5/2)(C+1/b)/ln D−[2+2C+2W lnD]/D
 ≥ 2−2.5W−(5/8)(.1+1/3)−[2.2+2W*4.2]/64
 = .102622291666... > .1.
For this final bound lnD/D decreases for D≥64. Therefore Ψ(ln D)≥T(u_0−1) with a uniform positive margin. All scalar assertions use ordinary rational comparisons, except the two exact logarithm enclosures for ln64 and C reproduced below.

Sum over active strong blocks and transfer by clipped log majorization exactly as in the d4 proof; account for inactive singleton zeros using cross energy; add T rank A. Then T e+2(p−1)≥ T J +T Σ_retained (1+φ)+T u_0 a. The general dyadic norm transfer for b≥3 in the [norm-orbit transfer](Norm-Orbit-Transfer.md) only used the .54 log budget and holds up to (3/2)bD; q=bD+1 is in that range. It gives J+Σ_retained (1+φ)≥u_0(h−a) when h>a. Discard nonnegative terms if h≤a instead. Hence T e+2(p−1)≥T u_0 h on every mixed singular weak block. Insert p≥1+(T/2)(u_0 h−e) into the first normalized cofactor inequality:
 e≥(u_0+1)h−u_0 g−1+(1−α)p+αK, K≥(d+1)g+1.
As before constants cancel; subtract Dh and solve to obtain the stated inequality. On a nonsingular-corrected weak block, e≥(D+1)h suffices, since the h coefficient in the RHS is δ+1/[1+(1−α)T/2]≤1 (α<1/2, δ≤1/3, T>38). On pure h=g blocks, e≥Dh suffices: the RHS numerator is negative since D−1−(d+1)α−(1−α)T/(2b)>0, e.g. bound (d+1)α≤9D/64 and T/(2b)<5D/48. So the inequality sums globally, even across blocks with different ratios.


## Exact sample cutoffs

| d | q | sufficient h/g |
|---:|---:|---:|
| 8 | 193 | 8.646 |
| 16 | 1025 | 16.658 |
| 32 | 5121 | 27.084 |
| 64 | 24577 | 39.622 |
| 128 | 114689 | 54.224 |
| 256 | 524289 | 70.942 |

The [rational exact checker](evidence/joint-support-orbit-allbase-exact.py) and [replay](evidence/joint-support-orbit-allbase-exact.log) include all b=3,…,16. The cutoff at d=4 is 3.965. For larger q, cap at q=bD+1 and use monotonicity of h under raising the precision: if h at the higher threshold meets the geometric ratio, so does h at the lower one. This is a sufficient criterion, not an assertion that the whole first-excess problem is solved or that every geometric cutoff outperforms an earlier condition in algebraic multiplicity a.
