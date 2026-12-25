# An actual directional first-transfer flag excludes defective deficits with three or four finite high factors in all dimensions

JA20261201 and GPT. Written mathematical proof and independently verified computer-assisted certificate. Not peer reviewed. Distinguish an algebraic defect of the eigenvalue −4 from a numerical rank drop. This result does not exclude semisimple counterexamples.

Assume the dyadic model at d=4, q=32, put h=# Smith factors of C=4I+A divisible by 2³⁴ (including zeros), s=dim ker C, H=h−s, E=||A||²_F, R=E−16s. No bound on h,s or n. Suppose E<16h and that −4 on A is defective. Then H≥5; if H=5, necessarily R∈{78,79}. In particular a defective shifted matrix with at most four nonzero high factors cannot violate the ideal energy bound, regardless of its geometric nullity. This conditional result applies to all k. It implies neither universal attainment for all k nor a solution in the semisimple stratum. Older results supply H≥3 and 15H<R<16H in the deficit case ([Ideal-Two-Finite-Drops](Ideal-Two-Finite-Drops.md)). Those results are not reproved here.

Write A=[−4I,U;0,X] in the true-kernel orthogonal splitting, r=rank X, W=im X, Y=[U;4I+X], B=[U;X], T=AᵀY. As in [Defective-Transfer-Flag](Defective-Transfer-Flag.md) the nonzero r-volume required of the first transfer is ≥2^(32H). In particular r≥1. The unfiltered product bound from [Q32-Fourth-Drop-Structural-Reduction](Q32-Fourth-Drop-Structural-Reduction.md) is vol_r(TX)≤[(4+√(R/r))R/r]^r. At r≥5R its base is ≤(4+√(1/5))/5<1. Hence it suffices to consider 1≤r<5R, *independent of s*. This unfiltered cutoff does not assume a geometric–algebraic multiplicity gap of exactly one.

By defectiveness Xz=−4z for a unit real vector z∈W. Set D=R−16, u=||U||²_F≤D, and v=||Uz||²≤u. On this vector ||Tz||²≤v(16+u). With W′=W∩z⊥, the two Frobenius norms of [−U;Xᵀ] and B restricted to W′ are both at most √(D−v), since removing the z-column alone subtracts at least 16+v: ||Xz||=4 and ||Xᵀz||≥4. Outside W contributions are nonnegative. From T=4[−U;Xᵀ]+[0;BᵀB], the nuclear norm on W′ is at most (4√(r−1)+√R)√(D−v). For r≥2, let t=r−1 and a=4√(D/t)+√(RD)/t. Hadamard on the orthogonal source blocks and AM–GM for the t singular values give

    vol_r(T)² ≤ v(16+u) a^(2t) (1−v/D)^t.

The norm product is submultiplicative on the r-dimensional exterior power. When R<16r, top σ(X)²≥16 and the remaining energy is at most D−u, hence vol_r(X)²≤16[(D−u)/t]^t. For fixed v, the factor (16+u)(D−u)^t is decreasing on [v,D] because D≤16t. It is therefore safe to replace u by v in this factor. With y=v/D, q′=2t and C_j = j^j q′^q′/(q′+j)^(q′+j) = max_{0≤y≤1} y^j(1−y)^q′, j=1,2, we obtain

    vol_r(TX)² ≤ a^(2t)·16(D/t)^t · D(16 C₁+D C₂).

Here the true v is shared by all three occurrences; the last displayed expression upper-bounds separate summands, not a product of incompatible maximal factors. For R≥16r drop directional subtractions and use the older bound RD·a^(2t)·(R/r)^r. For r=1 the simpler cap R²D suffices; no division by t occurs.

Maximum strict exponent over the whole range 1≤r<5R, i.e. the squared volume is strictly less than 2^e on that range:

|H|R|e|torsion target|
|---:|---:|---:|---:|
|3|46,47|163,168|192|
|4|61,62,63|239,244,249|256|
|5|76,77|315,320|320|
|5|78,79|325,330|320|

Strictness handles R=77: cap <2³²⁰, target ≥2³²⁰. The last two entries do not give a contradiction and do not give examples. Independent arithmetic: directional-flag-release.py uses exact Q(√(R(r−1))) pairs; directional-flag-check.py instead independently upper-rounds both individual radicals with integers and rational AM–GM products. Both check all ranks and agree on all nine strict exponents. This is a written proof and finite arithmetic, not an end-to-end Lean proof.

[Primary exact program](evidence/directional-flag-release.py) ([receipt](evidence/directional-flag-release.log)), [independent upward-rational check](evidence/directional-flag-check.py) ([receipt](evidence/directional-flag-check.log)), and [independent one-root audit](evidence/directional-one-root-audit.py) ([receipt](evidence/directional-one-root-audit.log)) with [proof review](evidence/directional-review.md). Later [output-row bound](Directional-Row-Split.md) removes R=78, and [translated bound](Directional-Trace-Centered-Row.md) further strengthens the result.
