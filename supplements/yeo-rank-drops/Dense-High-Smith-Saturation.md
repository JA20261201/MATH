# A dimension obstruction when the high Smith factors fill most of the matrix

JA20261201 and GPT. Written proof with exact scalar controls, not peer reviewed.

**Theorem.** In the dyadic base-four problem at precision 32, put C=4I+A with A an integral n-by-n matrix, E its squared Frobenius norm, h the number of Smith factors of C divisible by 2³⁴ (zeros included), s the rational nullity, and H=h−s. Let x₀ be the positive solution of x log₂(16+80/x)=68. If E<16h, then H>0 and

    n−h > (x₀−1)H,        15.43779 < x₀ < 15.43781.

In particular, by the previously proved all-dimension obstruction H≥3, the number of factors **not** reaching the threshold must be at least 44. Thus F_k=16k for all n≥k with n−k≤43, with no upper bound on k; the same holds at every q≥32 by monotonicity. This is a different regime from a theorem for every dimension but fixed k. It does not rule out the remaining dimensions.

Write M=n−s, R=E−16s. Split off the orthogonal true kernel of C, so that A=[−4I,U;0,X], with X of order M and R=||U||²+||X||². Thus 0≤R<16H and H>0. Let δ be the algebraic multiplicity of −4 in X and v the algebraic multiplicity of +1 there. By Schur triangularization the total squared eigenvalue moduli of X is at most R, so δ<H. The residual characteristic polynomial after removing these two integer eigenvalues is monic integral, nonzero at 1 (constant 1 if empty). Its roots λ, counted with multiplicity, satisfy Σ|λ−1|²≥number of roots, by the integral value and AM–GM. In particular 2Σ Re λ≤Σ|λ|². Restoring the exceptional roots gives

    2 tr X ≤ R + v − 24δ.

**First bound (v≤24δ).** The gcd Δ of all nonzero M-minors of C is the product of its finite Smith factors and is divisible by 2^(34H). Cauchy–Binet on the exterior power yields Δ≤product of the M positive singular values of C. The latter is ≤(||C||²/M)^(M/2). Here ||C||²=16M+8 tr X+R, hence 68H≤M log₂(16+5R/M). The inequality R<16H is strict.

**Second bound (v>24δ).** Remove the saturated rational generalized −4 lattice for A by integral change of basis and let C′ be the induced nonsingular quotient; the dimension removed is a=s+δ. Modulo 2³⁴ the image of C′ is a quotient of the image of C, so needs at most n−h generators as a finite abelian 2-group. The Smith decomposition shows C′ therefore has at least h−a=H−δ finite high factors. In its determinant the v eigenvalues 5 contribute no binary valuation. For the M′=M−δ−v remaining shifted roots, with R′=R−16δ−v, the above angular bound gives

    68(H−δ) ≤ M′ log₂(16+5R′/M′).

Indeed the monic integer polynomial in unshifted roots has neither −4 nor 1 as a root, so its values at −4 and 1 are nonzero integers. Its root energy is ≤R′ and its first moment is at most half that energy. Apply AM–GM to |4+λ|². M′>0 because H−δ>0 and the determinant valuation is positive. R′<16(H−δ). This derivation uses the energy of eigenvalues in the original orthogonal split, not a bound on a nonorthogonal integral quotient norm.

The function f(x)=x ln(16+80/x) is strictly increasing for x>0: f′(x)=ln(16+80/x)−80/(16x+80)>ln16−1>0. It tends to zero at zero and to infinity at infinity. In the first case M>x₀H. In the second M′>x₀(H−δ) and M−M′=δ+v≥25δ (strict when δ=0); since x₀<25 this again gives M>x₀H. Finally n−h=M−H and H≥3 by [the finite Smith gap](Ideal-Two-Finite-Drops.md), yielding the stated integer corollary. If a feasible k has h≥k then n−h≤n−k≤43, so E≥16h≥16k. The diagonal −4 deletion constructs equality at every q≥32.

For comparison, primitive-cofactor, bounded-nilpotency and generator-localized proofs already use the maximal-minor and saturated quotient divisibilities, and the shifted-root angular estimate is from [the shifted-root angular estimate](Semisimple-Zero-and-Q36-Obstacle.md). The additional step here is the +1 versus defective −4 trace/odd-determinant split and the resulting dimension-to-*finite*-high-factor inequality, without hypotheses on the spectrum. This is not a priority claim.

[Exact rational check](evidence/dense-high-smith-check.py) · [receipt](evidence/dense-high-smith-check.log).

[Independent mathematical audit](evidence/dense-smith-independent-review.md) · [independent scalar receipt](evidence/dense-smith-independent-review.log).

**Further strengthening:** [the three-finite obstruction](Universal-Three-Finite.md) and [arithmetic angular dimension bound](Shifted-Root-Dimension.md) together prove the all-k ideal plateau for n−k≤58.
