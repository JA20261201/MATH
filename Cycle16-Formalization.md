# Actual integer matrix and thin-QR proof interfaces

**JA20261201 and GPT · 29 December 2026.** Continuation of [Cycle 15](Cycle15-Formalization.md).

## Mathematical improvement

The [direct Schur-column proof](supplements/yeo-rank-drops/Direct-Schur-Torsion.md) establishes the coarse full-torsion bound and equality classification by a much shorter route, without the interpolation on powers. The two-energy envelope distinguishes zero-eigenvalue columns from the others and can be exact for large scalar matrices. When the shifted matrix kernel is coordinate (in particular for an invertible shifted matrix), the same volume argument improves the previously weighted nullity exponent to the first nullity. These are written theorems, with precise hypotheses; the unrestricted first-nullity claim is not made. The general weighted profile remains a separate potentially stronger bound.

## Integer lower bound

- [Cycle16SmithCoordinates](lean/Cycle16SmithCoordinates.lean) constructs the actual integral cokernel, characterizes equality of classes by diagonal residue conditions (zero pivots included), and bijects its torsion with the finite product of residues from positive entries given an integral diagonalization.
- [Cycle16SmithCard](lean/Cycle16SmithCard.lean) uses finite cardinalities to derive the full mixed-factor and uniform marked-slot lower bounds for actual target torsion, with supplied source and target certificates. The whole target cokernel need not be finite.
- [Cycle16MaximalMinor](lean/Cycle16MaximalMinor.lean) proves diagonal-product divisibility via an explicit all-order recursive signed expansion, deriving the multilinear laws. [Cycle16MathlibMinor](lean/Cycle16MathlibMinor.lean) proves the corresponding exact factorization, divisibility and magnitude bound for actual standard Matrix.det selected minors.
- [Cycle16SmithMinorBridge](lean/Cycle16SmithMinorBridge.lean) combines the two actual diagonalization certificates with selected nonzero standard maximal minors to derive the uniform lower bound directly, including the quotient factor and no extra factorization premise. [Cycle16MinorExistence](lean/Cycle16MinorExistence.lean) then derives existence of the nonzero target minor from the same target diagonalization, rather than assuming a maximal-minor selection oracle.
- [Cycle16RealLog](lean/Cycle16RealLog.lean) connects actual integer secant divisibility to a real logarithm inequality, and finite cardinality plus minor divisibility to the logarithmic lower bound, as well as the real logarithm tangent and group energy estimates.

## Analytic upper bound

- [Cycle16QRGram](lean/Cycle16QRGram.lean) derives the final Gram-block energy estimate against an orthonormal frame from the actual matrix coordinates.
- [Cycle16ThinQR](lean/Cycle16ThinQR.lean) constructs a thin Gram–Schmidt frame over a scalar domain with positive square roots, from the independent columns; the positive diagonal is bounded by column norm.
- [Cycle16RealQR](lean/Cycle16RealQR.lean) uses the standard real inner-product-space and Matrix APIs: a nonzero selected determinant forces linear independence; actual thin QR yields a positive diagonal and exact determinant factorization for a rectangular stage. [Cycle16QRChain](lean/Cycle16QRChain.lean) iterates this for arbitrary finite chains, with a nonzero terminal minor and exact real-log product identity (the terminal factor is not set to one).

## Critical-height interface

[Critical cofactor certificate](supplements/unscaled-rank-saving/Critical-Cofactor-Certificate.md) gives a written SVD-free augmented-pivot existence argument in arbitrary dimension. [Cycle16CriticalCofactor](lean/Cycle16CriticalCofactor.lean) checks explicit three-dimensional integer-minor vanishing and cofactor/projective estimates; [Cycle16RealCofactor](lean/Cycle16RealCofactor.lean) checks the actual unscaled real coordinate-ratio error from the residual assumptions. The dimension-three bound is not a full arbitrary-dimensional critical-height proof.

## Scope

The pinned Lean 4.37.1/Mathlib source replay checks these 13 new modules and 72 named reports using only the standard axioms. No claim of independent priority, a whole-matrix theorem in Lean, or a complete critical-height normal-form derivation. Smith decomposition existence and construction of the original coordinate-to-orthogonal stage chain, and final assembly into a consumer-facing theorem, remain separate tasks. The published proof packages and license are unchanged.
