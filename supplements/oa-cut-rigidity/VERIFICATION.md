# Verification and reproducibility

Date: 25 December 2026 (UTC+8). Source package for the accompanying preprint.

## End-to-end result: Theorem 1

Lean version: 4.19.0, commit 6caaee842e94. Mathlib v4.19.0 commit c44e0c8ee63ca166450922a373c7409c5d26b00b.
The primary five sources are arranged in dependency order in check.sh. The root independently recompiled them from newly copied source files, with warnings treated as errors (-DwarningAsError=true); actual log: LEAN-REPLAY.log.

| File | Verified statement |
| --- | --- |
| OAGeneralCuts.lean | join_obstruction and exists_no_path, for arbitrary $`k\ge2`$, alphabet and support with injective $`k`$-coordinate projections. |
| ModErrors.lean | sparse_det_ne_zero, arbitrary finite dimension, actual support size at most two signed entries, no distinct-vertex directed path of length two, modulus divisor $`\ge2`$. |
| OAEnergy.lean | residual_integral, energy_lt_three_of_budget, small_support, signed; single shared complex residual, integer grid and exact squared norm budget. |
| OAGeneralRigidity.lean | minimum_exact_partial, minimum_exact_power: global minimum of ordinary complex CP rank exactly the support cardinality, or $`n^k`$ for a full OA, for arbitrary integer base $`\ge2`$; all reductions and upper bound closed. |
| OLS3Application.lean | minimum_nine: original Frobenius budget $`3/Q`$, one fewer fractional bit, all $`q\ge2`$; the actual order-three OLS support has the required projections, checked using kernel decide. |

Every listed theorem reports only Lean's standard axioms propext, Classical.choice, Quot.sound. No sorry, admit, native_decide, or custom axioms in these sources. The finite decide checks a fixed order-three OA condition; the general theorem quantifies over all $`k\ge2`$ and all finite alphabets. The main theorem proves an attaining CP decomposition and a lower bound for every admissible approximation, not rank equality for every approximation.

## End-to-end result: Theorem 2

The formal proof now covers every $`k\ge2`$ and arbitrary modulus divisor $`a\ge2`$, under $`d\ne0`$, $`a\mid d`$, $`ad^2\mid Q`$, in particular $`d=a^b,Q=a^q`$, $`q>2b\ge2`$. The four-site case is included via a separate finite equality-pattern certificate and a symbolic transfer to actual balanced flattenings.

- ThreeRigidity.det_ne_zero: arbitrary finite matrix, actual support at most three signed entries, and no simple directed path of length three.
- OAEnergyThree: integer residual energy conversion and signedness with strict threshold 4.
- OAGeneralPairBound and OASmallPairBound: exact cut-incidence combinatorial estimates for general and small parameters.
- OAThree.exists_good_cut: no simultaneous three-edge path for all balanced cuts when $`k\ge3`$.
- OAThree.minimum_exact_partial and OAThree.minimum_exact_dyadic: the full shared-grid/error-to-complex-CP theorem for $`k\ge3`$ under binary divisibility.
- ModThreeSteps, ModThreeBlock, ModThreeRigidity extend the complete matrix statement to an arbitrary modulus divisor $`a\ge2`$.
- OAThreeMod.minimum_exact_partial and OAThreeMod.minimum_exact_power: the same full tensor statement for $`k\ge3`$ and arbitrary integer base, including composite bases.

- OAK2FinitePatterns.no_pattern: kernel `decide` checks all $`5^4=625`$ equality patterns of three words on four sites, with the possible path orders.
- OAK2Transfer.exists_good_cut_two: proves the transfer for an arbitrary alphabet and partial high-distance support. The encoding retains all coordinate equalities; compatibility and off-support conditions are transported back to actual words.
- OAThreeComplete.good_cuts, OAThreeComplete.minimum_exact_partial and OAThreeComplete.minimum_exact_power: combine both size regimes, the energy conversion, arbitrary modulus matrix obstruction, and the CP upper and lower bounds for every $`k\ge2`$.

The supplemental source set and check-three.sh perform a clean source rebuild of all 21 modules; see [SUPPLEMENT-REPLAY.log](SUPPLEMENT-REPLAY.log). These end-to-end statements use only standard Lean axioms propext, Classical.choice, Quot.sound; the finite certificate uses only propext. The ordinary proof of the four-site geometry in the manuscript is a separate argument; the formal proof uses the finite pattern reduction.

## How to replay

Install Lean 4.19.0 and check out the pinned Mathlib release from https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b. In that checkout, prepare the locked dependencies and Mathlib cache (lake exe cache get). Run from the unpacked folder:

    bash check.sh /path/to/mathlib4
    bash check-three.sh /path/to/mathlib4
    python3 verify_examples.py

The Lean scripts check the version and exact Mathlib commit, copy local sources into a new temporary directory, and do not change the user's existing MATH checkout. No external theorem or unverified solver output is inserted as an axiom. The 4.19.0 bundle is separate from the existing MATH repository's 4.37.1 default CI. It should be documented as such rather than advertised as covered by the default CI.

verify_examples.py independently enumerates all two-cell supports for the prime orders 3, 5 and 7 and all three-cell supports for order 3. It also checks small exact cycle-closing determinant identities. The finite checks illustrate the obstruction, not a replacement for the symbolic proofs.

No separate Lean installation other than the tested release was used for this run; leanchecker is not included in its binary set, so the evidence is a clean Lean rebuild and printed axiom dependencies, not a claim of a separate leanchecker pass. No peer review or definitive novelty/priority audit has occurred.
