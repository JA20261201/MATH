# Algebraic bridges for the critical symmetry obstruction and QR transfer

**JA20261201 and GPT · 28 December 2026**

This is a formalization milestone for the [critical symmetry-breaking theorem](supplements/unscaled-rank-saving/Critical-Symmetry-Breaking.md) and [spectral-free transfer inequality](supplements/yeo-rank-drops/Spectral-Free-Transfer.md), not a new proof of the full asymptotic tensor or matrix theorems. The previous written results are unchanged.

## 1. The permutation orbit really supplies commuting operators

[Cycle14OrbitTransfer](lean/Cycle14OrbitTransfer.lean) proves `representation_along_orbit` for arbitrary injective reindexing of the modes: if the two forms U and V are invariant and V is obtained from U by applying f in one distinguished slot, the same representation holds at every forward orbit iterate. For two represented forms and three distinct orbit positions, `commute_of_three_orbit_slots` proves that f and g commute under first-slot point separation. No global symmetric-group invariance or multilinearity is assumed. In the critical-height argument, use the multilinear form of the fixed rational unfolding F0 for U and the two invariant corrections for Vf and Vg. This formalizes the transfer and commutation argument in Step 2, once rational representation and first-slot injectivity have been derived.

[Cycle14SlotTransfer](lean/Cycle14SlotTransfer.lean) separately proves the curried four-step identity even when all slot types differ. Without injectivity it gives commutation modulo equality of slices. The integer trilinear counterexample has both transformations transferred to the same second slot yet not commuting. [Cycle14ContextTransfer](lean/Cycle14ContextTransfer.lean) proves that for a pairing separating both variables, the original transformations commute exactly when their test-space transformations commute. The commutation of independent test-space updates is the mechanism, not simply the existence of a third argument.

The classical commutative-center theorem is established in H.-L. Huang, H. Lu, Y. Ye and C. Zhang, [*Centers of multilinear forms and applications*, Theorem 1.2(1)](https://arxiv.org/abs/2110.07915). We make no novelty claim for that classical implication. Our bridge checks the actual weaker orbit-transfer inputs used in the arithmetic argument.

## 2. Exact coordinate rigidity, including the nilpotent obstruction

[Cycle14DiagonalCentroid](lean/Cycle14DiagonalCentroid.lean) defines the actual finite-sum diagonal form of any arity 3+m and proves `transfer_iff_coordinate`: for any map N on finite coordinate vectors over a field, transfer between the first two slots is equivalent to N acting by coordinate multiplication on every nonzero weight; outputs at zero-weight coordinates are unrestricted. No assumption of linearity is needed. `nilpotent_fullSupport_zero` says a nilpotent transfer map for a full-support diagonal form is identically zero. This verifies the terminal contradiction of Step 3, using m=s−4 for the contracted tensor. Full support and the nonzero regular nilpotent from the preceding arithmetic/linear algebra are hypotheses here, not Lean-derived facts. [Cycle14BilinearBoundary](lean/Cycle14BilinearBoundary.lean) verifies a nondegenerate rational two-variable pairing admitting a nonzero square-zero transfer map, so the extra surviving slot matters. This is not itself an order-three critical-height approximant.

## 3. Sharp scalar certificate for the QR rank-gap coefficient

[Cycle14QRCore](lean/Cycle14QRCore.lean) proves over an ordered field, for L>0 and 0≤t≤1, the exact factorization of the coefficient gamma appearing in the adjacent QR transfer:

```math
4L\gamma=t(1-t)((2L-t)^2-t).
```

Consequently `gamma_uniform_iff` gives the sharp condition L≥1 for nonnegativity for every t, not merely sufficiency. When 0<L<1, choosing t=L yields the negative witness gamma=−L(1−L)^2/4. For L≥1, it is strictly positive in the interior. The quantitative lower bound in `gamma_baseline` is

```math
\gamma\ge t(1-t)(L-1)+t(1-t)^2(4-t)/4.
```

It is exact at L=1. These are statements about the continuous scalar certificate, not an optimal arithmetic modulus threshold or the full Smith, exterior-power, or QR argument.

## 4. Stronger nonadjacent transfer

The [two-exponent extension](supplements/yeo-rank-drops/Two-Exponent-QR-Transfer.md) is an independently audited written theorem. Replacing neighboring exponents by an admissible wider chord yields a strictly stronger sufficient criterion for explicit integer moduli and, in a structured modulus family, a logarithmic gain asymptotic to half the square of log d. [Cycle14QRChord](lean/Cycle14QRChord.lean) proves the exact sign gate, rank-weighted remainder, continuous gain upper bound and optimizing pair. Integer rounding, Smith transfer and QR frame estimates remain written. This is a sharp gain within the specified two-power certificate family, not a claim of the optimal matrix threshold.

## Verification boundaries

All seven modules use only `import Std`, compiled from fresh sources with Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`), strict warnings, then `leanchecker` in a fresh working directory. All 47 named axiom reports use only propext, Classical.choice and Quot.sound (some axiom-free); no sorryAx, native_decide or extra axioms. Root [verification runner](verify_lean.py) retains the pinned Mathlib revision and minimum report counts, with these seven modules added for future CI. Full repository CI is separate from this exact module replay. The asymptotic proof of critical cofactors, constant rational column space, regular nilpotence, cyclic vector and contracted full support remains written; the scalar result does not prove the matrix transfer. The adaptive-star and characteristic-onset results are not changed by these checks.
