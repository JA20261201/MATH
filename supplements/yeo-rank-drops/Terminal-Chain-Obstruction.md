# A terminal nilpotent-chain obstruction and a sharper three-drop plateau

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed; no priority claim.

We continue Yeo's [§9 question](https://hexagonmath.org/pdf/2612.05691v1). This independently audited written proof improves the plateau from q≥35 in [our previous note](Three-Drop-Refinement.md) to **F_3=48 for every q≥33, d=4, n≥3**. Thus for d=4,k=3 the path lower is known through q=28 and the deletion plateau from q=33 onward; q=29,30,31,32 remain to be settled in the full model. Attainment of the path minimum requires sufficient dimension as before. The new matrix argument is not yet completely Lean-verified. The finite-parameter scalar norm threshold and integer deletion deficit equality are machine-checked in [TerminalScalar.lean](high-precision-lean/TerminalScalar.lean).

## 1. A polynomial torsion-transfer lemma

Keep d=4, C=4I+A for integral A, q≥1 and modulus N=4·2^q. Suppose that C has real nullity s equal to the algebraic multiplicity of −4 in A. On an orthogonal decomposition ker C and its perpendicular, write
```math
 A=\begin{pmatrix}-4I_s&U_0\\0&X\end{pmatrix},
 \qquad C=[0\ Y],\quad Y=\binom{U_0}{4I+X},
 \quad R=\|A\|_F^2-16s=\|U_0\|_F^2+\|X\|_F^2 .
```
Let m be the dimension of the sum of the nonzero generalized eigenspaces of X, f their monic characteristic polynomial (or f=1 if m=0), and J the rank of the nilpotent part of X. Thus r=rank X=J+m=rank A−s. Set v=v₂(|f(−4)|), which is defined since −4 is absent from X. The invariant quotients can be formed over rational lattices; f is monic integral by factoring the integral characteristic polynomial of A at 0 and −4. Suppose that coker C has a torsion element of order N (this is exactly the presence of an N-divisible nonzero Smith factor, hence holds when h>s).

The saturated generalized −4 lattice quotient, which is ker C because s is the algebraic multiplicity, defines an integral matrix X' rationally similar to X. The resulting C'=4I+X' is nonsingular. A torsion class of order N in coker C maps injectively on torsion: a rational image vector in ker C is zero because the eigenvalue zero of C is semisimple. More explicitly, if z is torsion then z lies in the rational image of C, and if its projected class vanishes then z−Cx lies both in that image and ker C, so z=Cx. On the finite coker C', any polynomial annihilating X' evaluates at −4 to an annihilator of the group. If ℓ is the nilpotent index of the generalized-zero part (0 if that part is absent), x^ℓ f(x) annihilates X'. Therefore 2+q≤2ℓ+v. Since ℓ≤J+1 when the nilpotent part is nonzero, we have δ=2J+v−q≥0.

**Terminal lemma.** Suppose J≥1, R≤r−1, and δ∈{0,1}. These hypotheses are impossible.

For proof, the annihilator inequality gives ℓ≥J+1−δ/2, so ℓ=J+1. The nilpotent part consists of one Jordan chain of length J+1 and possibly additional length-one chains. In an orthogonal decomposition into the generalized-zero subspace and its orthogonal complement,
```math
 X=\begin{pmatrix}N_0&U_1\\0&D\end{pmatrix},
```
where N₀ is nilpotent, D is invertible of dimension m, and f(D)=0. Write N₀^J=τ w zᵀ with unit real vectors w,z, and τ its nonzero singular value. On the nested orthogonal kernel layers ker N₀^i minus ker N₀^{i−1}, multiplication by N₀ strictly lowers the layer index. The only nonzero action of N₀^J is from the last layer to the first and is the product of the J consecutive adjacent blocks. Their squared Frobenius energies have sum at most ||N₀||²_F. Submultiplicativity and AM–GM give
```math
 \tau\le(\|N_0\|_F^2/J)^{J/2}.
```
The polynomial matrix X^J f(X) has range in ker X because X^{J+1}f(X)=0. Its upper left block is f(0)N₀^J, lower blocks vanish, and commutation with X gives its upper right block as −f(0)N₀^J U₁D⁻¹. For m=0 the upper right block is absent and f(0)=1.

Define the integral matrix T=C A^J f(A). It has rank one since Y has full column rank and X^J f(X) is rank one, and its image lies in ker A. On the unit vector (w,0) in ker X, Y has norm at most sqrt(16+||U₀||²_F). The squared norm of the row multiplier f(0)(zᵀ,−zᵀU₁D⁻¹) is
```math
 \det(D^TD+(z^TU_1)^T(z^TU_1)),
```
by the determinant lemma and f(0)=±det D. AM–GM bounds this by ((||D||²_F+||U₁||²_F)/m)^m when m>0; for m=0 take that factor as 1.

Combining these bounds by weighted AM–GM, with a=||U₀||²_F and r=J+m,
```math
 \|T\|_F\le\sqrt{16+a}\,((R-a)/r)^{r/2}
 \le4(R/r)^{r/2}.
```
The last inequality follows since (16+a)(R−a)^r is nonincreasing on 0≤a≤R when R≤16r (differentiate, or compare its logarithmic slope). All arguments are over finite-dimensional real inner-product spaces.

On the other hand multiplication by the polynomial p(A)=A^J f(A) maps torsion of coker C into torsion of coker T. Its kernel is killed by p(−4), exactly as in [the torsion-transfer proof](High-Precision-Extensions.md). Restricted to a cyclic subgroup of order N, its image has order divisible by 2^(2−δ). For the integral rank-one matrix T, the order of coker torsion is the gcd of its entries. Hence every entry is divisible by 2^(2−δ), and the norm is at least 2^(2−δ).

If δ=0, R<r makes the upper bound strictly below 4, a contradiction.

If δ=1, the norm bound gives ||T||²_F≤16(1−1/r)^r<8. The last strict inequality holds for r>1 by Bernoulli's inequality applied to (r/(r−1))^r>2; for r=1 the norm is zero. Since every entry is even and T≠0, T has exactly one nonzero entry, ±2. Let i be its row. We have A e_i=0 and e_i∈im A: the first follows from the image of T lying in ker A, and the second follows from J≥1 and commutation of A with C. Thus A has zero column i and a nonzero row i.

Remove coordinate i, obtaining principal matrices A', C'=4I+A'. The rank of A' is rank A−1, since the image of A contains e_i and the projection along e_i removes one image dimension. Its energy decreases by at least one. The characteristic polynomial of A loses exactly one zero root, since the deleted column was zero. Real nullity of C' is still s and equals the unchanged algebraic multiplicity of −4. The quotient map coker C→coker C' has kernel generated by [e_i], killed by 4 since C e_i=4e_i. The cyclic torsion subgroup of order N therefore maps to a group containing a cyclic class of order N/4; replace q by q−2. Consequently J decreases by one, r by one and R by at least one; m,v remain unchanged and δ=1 remains unchanged, as does R≤r−1. At each step with J≥1 the new q=2J+v−1≥1, so the hypotheses on the modulus are valid. Repeat until J=0, where r=m and R≤m−1. But the nonzero residual eigenvalues of A have product of squared absolute values at least 1 by the integral polynomial f(0)≠0, hence Schur's bound and AM–GM give R≥m (also for m=0). Contradiction. This proves the terminal lemma without enumeration of matrices.

## 2. Excluding q=33 and q=34 when s=2

At d=4,k=3, q≥33, suppose E≤47. The previous paper excludes s=1 at q=33 and for all q≥34, the nonsingular lower excludes s=0, and s≥3 has energy at least 48. Only s=2 remains. Schur's bound makes the algebraic multiplicity of −4 exactly 2. The rank cost lemma in [the previous note](Three-Drop-Refinement.md) gives u=rank A≤19; its characteristic budget q≤2(u−2)+2 gives u≥18 for q≥33. So r=u−2 is 16 or 17 and R=E−32≤15<r. We have m≤15 by the product and Schur bounds, hence J=r−m≥1.

For r=16, the characteristic budget before the final estimate is q≤2J+v≤2r+2. At q=33 or 34 this implies δ∈{0,1}. For r=17, E=47 and W=28. Section 4 of the previous note proves solely from those energy/rank constraints (no assumption on q was needed once they were obtained) that all nonzero characteristic factors of X contribute at most one to the 2-adic valuation of f(−4); hence v≤m and 2J+v≤2r=34. Again for q=33 or 34 we have δ∈{0,1}. The terminal lemma rules out both branches. For q≥35 invoke the previous plateau theorem, or monotonicity in q from q=33. The diagonal deletion construction gives exact value 48 at all n≥3.

This bound deals with arbitrary integral A, including nonnormal matrices with nontrivial nilpotent chains. It is not the full unrestricted rank-drop theorem for all b,k; the remaining precisions at d=4,k=3 and the general intermediate regime remain open. The new proof relies on the prior paper's separately reviewed Gram and characteristic budget lemmas, not on the assumption that a matrix is normal. All new matrix arguments remain written proofs pending complete Lean formalization.
