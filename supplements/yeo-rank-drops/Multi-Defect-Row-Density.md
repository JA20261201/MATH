# An affine obstruction from all defective rows at once

JA20261201 and GPT. Written proof, elementary rational constants, not peer reviewed or an end-to-end formalization.

With notation and scope of the [multi-defect flag](Multi-Defect-Density.md), suppose ℓ>0, q≥32, and E<16h. Then

    2q H < (633/125)(R−16ℓ) + (25/4)ℓ.

In particular **1216 H>5341 ℓ**. More precisely the inequality compares the actual high-factor count, residual energy, and number of nontrivial exceptional Jordan chains in every dimension, not just the integer cut H≥4ℓ+1. It can be combined with R<16H to give **76R>5341ℓ**. This does not bound individual chain lengths. The [single-direction translated bounds](Directional-Trace-Centered-Row.md) remain stronger for certain small integers.

**Proof.** As in the basic flag, a genuine deficiency forces y=R/r<2 (otherwise the established first-transfer volume bound immediately contradicts 4R<64H). Normalize b=R/ℓ, t=r/ℓ−1, D=b−16>0, v=||U|Z||²_F/ℓ, w=(||U||²_F−||U|Z||²_F)/ℓ, k=D−v, where Z=ker(X+4I), W'=im X∩Z^⊥. Then t>b/2−1>7, v,w≥0 and w≤k. In particular x=k/t<2. Values v=0, k=0 or w=k give zero volume, so use v>0, k>w, x>0.

Let ζ=||P_{W'}Xᵀ|Z||²_F/ℓ. The orthogonal projection of Xᵀ|Z back to Z is −4I. Therefore the linear term in T|W' has nuclear norm ≤4ℓ√(t(k−ζ)). Split the output of the quadratic term BᵀB|W' into Z and Z^⊥. The latter has nuclear norm ≤ℓk by Frobenius Cauchy–Schwarz and ||B|Z||²_F=ℓ(16+v); the former is (U|Z)ᵀ U|W'−4 P_Z X|W', of nuclear norm ≤ℓ√(vw)+4ℓ√ζ, since its rank on the X term is at most ℓ. Combining √(t(k−ζ))+√ζ≤√((t+1)k), we obtain

    ||T|W'||_* / ℓ ≤ 4√((t+1)k)+k+√(vw) = M₁.

Hadamard along Z and W', the block bound on vol(T|Z) in the basic flag, the same constrained bound for vol_r(X), and AM–GM on the tℓ remaining singular values give the continuous row comparison

    vol_r(TX)^(2/ℓ) ≤ 16 v(16+v+w) [(M₁²(k−w))/t³]^t.        (1)

This generalizes the one-row bound to arbitrary multiplicity. To extract an affine inequality let M₀=4√(tk)+k=t(4√x+x). By √(1+1/t)≤1+1/(2t), M₁−M₀≤2√x+√(vw). Using ln(1+z)≤z, ln(1−z)≤−z and 16+v+w≤(16+v) exp(w/(16+v)), the excess of the natural logarithm in (1) over

    ln(16v(16+v)) + 2t ln(x(4+√x))

is at most

    4/(4+√x) + 2√(vw)/(√x(4+√x)) − w(1/x−1/(16+v))
    ≤ 1 + v/14.

Indeed x<2 gives 1/x−1/(16+v)≥7/(8x); maximizing the resulting quadratic in √(w/x) gives 8v/[7(4+√x)²]≤v/14. The scalar tangent in the basic flag at c=1,p=39/50 proves

    2 ln(x(4+√x))/(x ln 2) < G = 633/125   (all x>0).

Thus 2t ln(x(4+√x))<Gk ln2 and k=D−v. Finally 16+v≤16 exp(v/16), so (1) is strictly less than

    2^(GD) · 256 e v exp(−d₀ v),    d₀=G ln2−1/14−1/16.

The maximum of e v exp(−d₀v) on v≥0 is 1/d₀. Rational arithmetic gives 256/d₀<2^(25/4). At the actual precision q (not merely its q32 relaxation), the [j=1 torsion transfer](General-Stacked-Thresholds.md) requires vol_r(TX)²≥2^(2qH). Taking base-2 logs gives the theorem. For the two final consequences, use q≥32 and multiply the affine inequality by 500 to get 32000H < 2532R−37387ℓ and substitute R<16H. Since R<16H gives 2000R<32000H, it also follows that 532R>37387ℓ. Dividing both inequalities by seven yields the displayed integer tests. No discretization of ℓ, r, v or w is part of the proof.

[Exact elementary constant check](evidence/multi-defect-row-density.py) · [receipt](evidence/multi-defect-row-density.log).
