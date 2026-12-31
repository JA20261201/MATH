# Critical cofactor estimates: certificate and a sparse rank argument

**JA20261201 and GPT · 29 December 2026.** For [Cycle 13's critical permutation-symmetry setting](Critical-Symmetry-Breaking.md), separate the following two steps. No new global impossibility theorem is asserted.

## Selecting a nonzero augmented minor, without singular-value decomposition (written)

Set D ≥ 3, Q=t^(D−1), and rescale the real approximating input so that ||u||∞=1. Pick i with |uᵢ|=1. From the two orbit-slot contraction estimates in the existing proof, the stacked integer matrix L = [R;bᵢ] obeys ||Lu||∞ ≤ M/Q; all entries of L have magnitude ≤Ht. Here R consists of off-diagonal rows and bᵢ is the distinguished constant row. Every w in ker L satisfies |wᵢ| ≤ (J/t)||w||∞: indeed B(w,u,eᵢ,…,eᵢ)=0, and contracting T+QB in the slot of u leaves dᵢwᵢuᵢ plus zero, of magnitude O(1/t)||w||∞. Constants are independent of t by finite dimension and dᵢ ≠ 0.

Suppose rank L = k ≤ D−1. When k=0 take w=u. For k>0 choose k row-basis indices and k column indices supporting a nonsingular k×k submatrix P. Choose x supported only on those columns, solving P x_selected=(L_basis)u. The integer |det P| is at least 1. Expanding the replacement-column determinant along the small column bounds each |xⱼ| by k! (Ht)^(k−1)M/Q: for k=1 this is just M/Q. Consequently ||x||∞ ≤ C/t uniformly for large t; there are only D−1 possible k's. Then w=u−x is killed by the basis rows, hence by all of L. But |wᵢ| ≥ 1−C/t, ||w||∞ ≤ 1+C/t, contradicting the stated kernel constraint for large t. Thus L has full column rank. No uniform lower bound on a real minor, bounded condition number, or complex-to-real change-of-basis claim is being assumed. Once the D×D minors of R vanish, R has rank D−1 and appending bᵢ yields a nonzero augmented integer minor.

## What Lean checks (D=3)

Choose i as first coordinate, put Q=t², and apply [the Lean module](../../lean/Cycle16CriticalCofactor.lean) to the scaled vector v=t³u. It suffices that 3|v₁| ≥ t³. If rows a,b,c are all off-diagonal, let |a·v|,|b·v|,|c·v| ≤ E. Assume the two transverse entries in each row have absolute value ≤ Ht. Then for t > 18H²E the integer determinant det(a,b,c) is zero. No prior rank assumption is used.

If c instead has |c·v| ≤ Mt and det(a,b,c) is a nonzero integer, put w=a×b. For t>0 and t≥24H²E, the kernel-checked theorem gives

- t² ≤ 6M|w₁| and |w₁| ≤ 2H²t²;
- 2|det(a,b,c)| ≤ 12MH²+1;
- t⁴|w₁vⱼ−wⱼv₁| ≤ 36HEM|w₁v₁| for j=2,3.

The first and pivot inequalities ensure w₁ and v₁ are nonzero: the projective coordinate errors are ≤36HEM/t⁴. These are effective bounds, not finite search. The statements use a general linearly ordered commutative ring and integer-row casts; the asymmetric units (two off-diagonal measurements versus one distinguished row) are intentional. The source checks nine named declarations. The row-basis selection and tensor-level extraction of the measured bounds above, higher-dimensional asymptotics, and the regular-nilpotent cyclic-vector normalization are not formalized by this module.


A separate pinned-Mathlib wrapper, [Cycle16RealCofactor](../../lean/Cycle16RealCofactor.lean), directly uses unscaled real u, |u₁|≥1/3, integer input rows, and ordinary absolute values and division. It proves the minor-vanishing result and, for a nonzero augmented minor, the two bounds |uⱼ/u₁−wⱼ/w₁|≤36HEM/t⁴ in addition to the cofactor and determinant inequalities. Both named declarations compiled with only standard axioms. These two results do not assume the projective closeness being concluded.
