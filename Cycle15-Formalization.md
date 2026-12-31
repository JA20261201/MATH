# Matrix-transfer and cyclic-contraction proof interfaces

**JA20261201 and GPT · 28 December 2026**

This round extends [Cycle 14](Cycle14-Formalization.md), adds a written full-cokernel torsion inequality with equality classification, and verifies nine new proof modules. It does not claim end-to-end verification of either asymptotic main theorem or an optimal rank-saturation modulus.

## 1. A new full-torsion inequality

[Nilpotent-profile torsion](supplements/yeo-rank-drops/Nilpotent-Profile-Torsion.md) refines the arithmetic transfer: the loss is a quotient of the cokernel of the shifted operator restricted to its nilpotent subspace. A filtration by kernels of successive powers bounds the prime exponents using their rank profile. Combining the full-order bound with the earlier spectral estimate gives a weighted nullity correction and exact equality classification: equality holds precisely for coordinate-diagonal matrices with entries $`-d,0,1`$. The note includes a strict separation between named sufficient tests, not a claim of improvement over every prior threshold. The full theorem and filtration are written mathematics; the exhaustive small-matrix check is supporting evidence.

[Cycle15SmithPower](lean/Cycle15SmithPower.lean) derives the integral telescoping identity, kernel representative characterization and injection of variable Smith residue boxes given Smith coordinates and the relevant annihilating power. [Cycle15SmithGram](lean/Cycle15SmithGram.lean) uses actual finite integer matrices and proves the transpose pairing and equality of kernels of $`A^tA^p`$ and $`A^p`$ for positive powers, then specializes the Smith injection. General Smith decomposition, finite group cardinality/determinantal divisors and the strengthened nilpotent filtration remain to be connected.

## 2. QR assembly and curvature

[Cycle15QRFrame](lean/Cycle15QRFrame.lean) derives the pairing bound for two finite orthonormal dyad frames and the weighted squared Frobenius norm bound for lists of such tests. [Cycle15QRAssembly](lean/Cycle15QRAssembly.lean) combines that bound, the matrix square completion and the Cycle 14 scalar identity to prove the weighted rank-gap inequality from the two per-exponent lower/upper estimates. Actual thin QR existence, the one-minor determinant estimate, and the Smith order input are not yet derived by this theorem.

[Cycle15GcdChords](lean/Cycle15GcdChords.lean) proves actual integer divisibility
```math
q_{a+r}^{r+s}\mid q_a^s q_{a+r+s}^r,\qquad q_p=N/\gcd(N,d^p),\quad N>0.
```
This is stronger than numerical discrete log convexity and does not require factoring the modulus. It also checks the structured coprime family. [Cycle15ValuationChords](lean/Cycle15ValuationChords.lean) proves the exact triangular gap for each valuation hinge in a finite nonnegative weighted profile and outer-chord dominance over nested inner chords. The real-log identification and floor asymptotics remain written.

## 3. Critical-height algebraic endpoint

[Cycle15CyclicSupport](lean/Cycle15CyclicSupport.lean) proves full support of the contraction at a cyclic anchor by propagation through the generating orbit; it then derives the order-at-least-four nilpotent obstruction without assuming nonzero diagonal weights. [Cycle15CubicSocle](lean/Cycle15CubicSocle.lean) proves orthogonality of sufficiently high nilpotent powers and the resulting vanishing weighted cubic. [Cycle15PrimitiveCubic](lean/Cycle15PrimitiveCubic.lean) proves the anisotropy of the explicit rational ternary cubic $`x^3+2y^3+4z^3`$ by integer descent and denominator clearing, and excludes the corresponding cyclic socle data. The existence of the required rational normal form, nonzero regular nilpotent and cyclic anchor from the actual critical-height estimates remains a separate upstream argument.

## 4. Reproducibility boundary

Nine new modules, 68 named reports; strict source compilation and separate official kernel replay on Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Standard axioms only (some declarations axiom-free), no additional axioms. The [root runner](verify_lean.py) includes all modules and retains its existing Mathlib lock. The full repository workflow result for this revision is separate from module-level testing.
