# Sharing the cross energy between the defective flag and the residual volume

JA20261201 and GPT · Written proof and exact rational integer-domain check. Not peer reviewed. No whole ninth-drop solution is claimed here.

Let notation be as in [the defective flag lemma](Defective-Transfer-Flag.md), at the base-four ideal precision: the residual matrix X has −4 eigenvector z of norm one, r=rank X, s is the original geometric nullity of 4I+A, R=||X||²_F+||U||²_F, D=R−16>0, and u=||U||²_F. On W=im X the factor T satisfies ||Tz||²≤||Uz||²(16+u)≤Ru. The other r−1 dimensional Hadamard factor retains its established cap

    A_r=[4√(D/(r−1))+√(RD)/(r−1)]^{2(r−1)}.

For r≥2 and R≤16r, the largest squared singular value of X is at least 16, while all squared singular values sum to R−u. Thus vol_r(X)²≤16[(D−u)/(r−1)]^(r−1). At fixed sum, the product bound follows by allocating 16 to the top and equally distributing what remains; this is an upper bound because (R−u)/r≤16. If D=u and r≥2, the stipulated positive rank already cannot occur.

Therefore

    vol_r(TX)²≤ R·u·A_r·16[(D−u)/(r−1)]^(r−1)
               ≤ (1/r)·RD·A_r·16[D/(r−1)]^(r−1).

Indeed for x=u/D in [0,1], the maximum of x(1−x)^(r−1) is attained at 1/r and is at most 1/r. This uses the same u in two factors of a *product*, not twice in an additive budget. For R≥16r the older coarse factor remains valid; for r=1 use ||Tz||²≤RD and ||X||²_F≤R. No cap on the ambient matrix dimension is imposed.

If E≤143 with h≥9, the [existing reduction](Ideal-Two-Finite-Drops.md) s≥4,H=h−s≥3,R>15H forces h=9, and exactly nine parameter tuples need examination. For a defective exceptional spectrum its algebraic multiplicity a≥s+1 and W=E−s−r>13a gives r≤R+2s−14. The first transfer requires vol_r(TX)²≥2^(64H). These strict upper endpoints on the exponent exclude every defective branch:

|s|H|R|upper exponent|target exponent|
|---:|---:|---|---|---:|
|4|5|76,77,78,79|305,310,314,319|320|
|5|4|61,62,63|236,241,246|256|
|6|3|46,47|165,170|192|

[Exact one-file reproduction](evidence/q32-ninth-defective-joint.py) · [receipt](evidence/q32-ninth-defective-joint.log). The calculation checks each integer rank using rational square-root overestimates with denominator 10⁹. This leaves only semisimple cases and gives no direct decision on the highest energies or whether F₉=144.

[Independent integer quadratic-ring verification](evidence/ninth-flag-independent.py) ([receipt](evidence/ninth-flag-independent.log)). It retains the exact scalar maximizer and yields tighter strict exponents 304,308,313,318 /235,240,244 /164,169, still all below the same nine targets.
