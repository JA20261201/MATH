# Lean proofs

[Verification guide](../FORMAL-VERIFICATION.md) · [Repository](../README.md)

[Cycle 18 results and evidence boundary](../Cycle18-Results.md) covers exact F4 witness data, partition counts and the scalar Schur-surplus transfer.

[Cycle 17 results and evidence boundary](../Cycle17-Results.md) includes actual image Smith-coordinate existence, gluing quotient/saturation and real scalar transfer.

[Cycle 16 proof interface ledger](../Cycle16-Formalization.md) records actual integer and real-analytic bridges, including the pinned Mathlib modules.

[Cycle 15 proof interface ledger](../Cycle15-Formalization.md) records the new matrix, integer modulus and cyclic tensor modules with their exact boundaries.

## Arithmetic matrix rank drops

The [historical Lean 4.34.1 supplement](../supplements/yeo-rank-drops/VERIFICATION.md) (with [current 4.37.1 replay route](../supplements/yeo-rank-drops/replay437.py), [fresh acceptance](../LEAN-VERIFICATION.md)) verifies the original integer and real error models, the all-k lower bound, the path equality test, and one-bit exactness in the stated ranges. [YeoMain.lean](../supplements/yeo-rank-drops/src/YeoMain.lean) exposes the final theorems. The unified CI adds a separate Yeo job, pinned to the upstream source and canonical Mathlib. The [high-precision addendum](../supplements/yeo-rank-drops/VERIFICATION.md#high-precision-addendum) adds a concrete strict bound plus conditional scalar and integer filter lemmas, with separate kernel replay; [the next two conditional modules](../supplements/yeo-rank-drops/VERIFICATION.md#three-drop-refinement) bring the combined replay to 30 modules; [terminal scalar checks](../supplements/yeo-rank-drops/VERIFICATION.md#terminal-chain-obstruction) add one more module with the stated conditional scope.
## Simultaneous-cut rigidity

The [current Lean 4.37.1 OA supplement](../supplements/oa-cut-rigidity/lean437/README.md) replays both sparse-error exact rank-minimum theorems for every even order starting at four, and the current CI includes it. The [4.19.0 original supplement](../supplements/oa-cut-rigidity/VERIFICATION.md) is retained as historical evidence. Main declarations: [OAGeneralRigidity](../supplements/oa-cut-rigidity/source/OAGeneralRigidity.lean), [OAThreeComplete](../supplements/oa-cut-rigidity/supplemental/OAThreeComplete.lean), [OLS3Application](../supplements/oa-cut-rigidity/source/OLS3Application.lean).

**Third rank loss: mathematical proof interfaces.** [FourierThirdWitness](../supplements/oa-cut-rigidity/lean437/current/FourierThirdWitness.lean) proves the uniform upper d²+2 for the actual matched ordinary CP model. [OA9ThirdLossFinite](OA9ThirdLossFinite.lean) checks the finite witness. [OA9ThirdLossKernel](OA9ThirdLossKernel.lean) proves the reverse-block identity from a saturated low-rank update, including the nine-by-three selector case. [OA9ThirdLossSafeProjection](OA9ThirdLossSafeProjection.lean) proves safe projection and localized exact lifting from contracting graph relations and a dimension lower bound. [Fresh targeted evidence](../supplements/oa-cut-rigidity/new-evidence/oa-third-loss-bridges-replay.log) records standard axiom dependencies and kernel replay. [SignedCover](../supplements/oa-cut-rigidity/lean437/current/SignedCover.lean) derives three disjoint non-loop cut positions from the original shared integral model and ordinary CP rank assumption. [CanonicalCover](../supplements/oa-cut-rigidity/lean437/current/CanonicalCover.lean) produces the common ordered support and genuine finite certificate from the canonical shared tensor hypotheses; [CanonicalGrid](../supplements/oa-cut-rigidity/lean437/current/CanonicalGrid.lean) starts from the unscaled admissible complex error, grid integrality and strict budget. [InverseCongruence](OA9ThirdLossInverseCongruence.lean) derives the second-order congruence from an integral-ring inverse and reverse entry. [OA9ThirdLossFiber](OA9ThirdLossFiber.lean) proves the final fiber algebra (zero/nonzero coefficient) with explicit integral-ring graph and residue inputs. Those hypotheses still need to be connected to the actual tensor, including border rank.

## Directed triangles

[Three-part paper](../CH-Three-Parts.md) · [中文论文](../CH-Three-Parts.zh-CN.md) · [Earlier paper](../CH-Partitions.md) · [Verification](../FORMAL-VERIFICATION.md#directed-triangles)

The graph development in the main check comprises 116 modules. The main three-part theorem allows arbitrary edges between parts under internal hypotheses. The general triangle conjecture is still open in this project.

### Three arbitrary extra vertices

[Paper](../CH-Three-Extra.md) · [中文论文](../CH-Three-Extra.zh-CN.md)

- [CHThrough98.lean](CHThrough98.lean) proves `CH.triangle_three_extra_66_to_98` directly. The combined result through 98 uses the external density theorem through 65. The order-99 example in this file is a solution of a reduced system of inequalities only.
- [CHCutTest.lean](CHCutTest.lean) states the two sets of constraints with a common total. [CHCutReduction.lean](CHCutReduction.lean) proves necessity when both quotient degrees are at most four. [CHCutOrders.lean](CHCutOrders.lean) reduces orders 75 through 98 to seven pairs, and [CHCutArithmetic.lean](CHCutArithmetic.lean) excludes them.
- [CHCutBounds.lean](CHCutBounds.lean) joins the [predecessor fiber](CHFourWitness.lean) with the [common successor](CHWitnessEscape.lean). [CHSeventyFivePoint.lean](CHSeventyFivePoint.lean) gives a separate derivation of the large cut used in the order-75 example.
- [CHThrough74.lean](CHThrough74.lean) proves `CH.triangle_three_extra_66_to_74` without a density input. Only the combined result through order 74 uses the separate finite theorem. The size test accepts 40 and 32 at order 75.
- [CHSixtySix.lean](CHSixtySix.lean) excludes 28 and 35. [CHSevenFibers.lean](CHSevenFibers.lean) characterizes equality in a cut. [CHSixtySixPoint.lean](CHSixtySixPoint.lean) forces simultaneous equality at one extra vertex. [CHSevenTriple.lean](CHSevenTriple.lean) finds a vertex with both successors inside a prescribed triple. [CHCommonTarget.lean](CHCommonTarget.lean) forces all witnesses to send to a common target.
- Start with [CHBothQuotients.lean](CHBothQuotients.lean). The main statement is `CH.three_extra_quotients`. The same file gives the expansion, prime, small-interior and order tests, the family `CH.triangle_four_five`, and the necessary structure at order 66. [CHThreeExtraAllOrders.lean](CHThreeExtraAllOrders.lean) joins the finite range with an explicit density premise.
- [CHWitnessCount.lean](CHWitnessCount.lean) counts witnesses. [CHRatio.lean](CHRatio.lean) and [CHRatioArithmetic.lean](CHRatioArithmetic.lean) bound the relative sizes using [CHFiveSevenths.lean](CHFiveSevenths.lean). [CHJointArithmetic.lean](CHJointArithmetic.lean) and [CHJointCount.lean](CHJointCount.lean) control all three cuts.
- [CHSmallQuotient.lean](CHSmallQuotient.lean) and [CHQuotientSteps.lean](CHQuotientSteps.lean) turn a large separated pair into a quotient and round both sides to whole fibers. [CHForcedContact.lean](CHForcedContact.lean) and [CHForcedQuotient.lean](CHForcedQuotient.lean) force a quotient of order at most thirteen on at least one side.
- [CHCycle.lean](CHCycle.lean), [CHFourCover.lean](CHFourCover.lean) and [CHReverseWindow.lean](CHReverseWindow.lean) place the first cut in a four-cycle and give a common successor for every witness. [CHExpandingExact.lean](CHExpandingExact.lean) and [CHBothFail.lean](CHBothFail.lean) rule out expansion in the second part. [CHExpandingArithmetic.lean](CHExpandingArithmetic.lean) and [CHSecondContact.lean](CHSecondContact.lean) bound its quotient degree. [CHWindow.lean](CHWindow.lean) gives a complementary estimate when the four-cycle occurs in the second part.

### Unequal parts and finite orders

[New paper](../CH-Finite-and-Unequal.md) · [中文论文](../CH-Finite-and-Unequal.zh-CN.md)

- [CHInCap.lean](CHInCap.lean) bounds each indegree. [CHSingleCount.lean](CHSingleCount.lean) counts arcs entering the remainder. [CHSingleArithmetic.lean](CHSingleArithmetic.lean) compares the two directions. [CHSmallThird.lean](CHSmallThird.lean) proves `CH.triangle_small_third` including arbitrary nonempty transitive parts plus one or two extra vertices. [CHDenseArithmetic.lean](CHDenseArithmetic.lean) and [CHDenseThird.lean](CHDenseThird.lean) add a three-vertex case using a quarter-order boundary.
- [CHThreeExtra.lean](CHThreeExtra.lean) proves `CH.three_extra_reduction` and `CH.triangle_three_extra_orders`. [CHFifteen.lean](CHFifteen.lean) and [CHProfiles.lean](CHProfiles.lean) give local bounds. [CHWeightedCount.lean](CHWeightedCount.lean), [CHWeightedUpper.lean](CHWeightedUpper.lean) and [CHResidueTwo.lean](CHResidueTwo.lean) settle order two modulo three.
- At orders divisible by three, [CHSharpThird.lean](CHSharpThird.lean) uses the stronger separation estimate. [CHHighDeficit.lean](CHHighDeficit.lean) and [CHDeficitFive.lean](CHDeficitFive.lean) handle one tight part with remaining defect at least eight or exactly five. See [CHFiveTraffic.lean](CHFiveTraffic.lean) and [CHFiveArithmetic.lean](CHFiveArithmetic.lean).
- [CHDeficitTwo.lean](CHDeficitTwo.lean) derives the exceptional vertices using [CHDivisorGap.lean](CHDivisorGap.lean), [CHTwoTraffic.lean](CHTwoTraffic.lean) and [CHTwoArithmetic.lean](CHTwoArithmetic.lean).
- [CHArbitraryThird.lean](CHArbitraryThird.lean) proves `CH.triangle_remainder_budget` and `CH.triangle_arbitrary_third` with just one transitive part. [CHLargeObstruction.lean](CHLargeObstruction.lean) exhibits an infinite family with nonexpanding first part. [CHLargeExample.lean](CHLargeExample.lean) realizes the degree condition by explicit cross arcs.
- [CHUneven.lean](CHUneven.lean) proves the common bounds, [CHUnevenOne.lean](CHUnevenOne.lean) and [CHUnevenTwo.lean](CHUnevenTwo.lean) treat one and two smaller parts, and [CHRounded.lean](CHRounded.lean) assembles the cases.
- [CHArithmetic.lean](CHArithmetic.lean) and [CHWeakArithmetic.lean](CHWeakArithmetic.lean) prove the divisor tests. [CHAtomTight.lean](CHAtomTight.lean), [CHAtomOrbit.lean](CHAtomOrbit.lean) and [CHAtomQuotient.lean](CHAtomQuotient.lean) derive the structure of a small atom boundary. [CHLex.lean](CHLex.lean) proves `CH.nonexpanding_iff_lex` for orders $`3r+1`$ to $`3r+3`$.
- [CHPower.lean](CHPower.lean) proves the strict shift by a finite descent. [CHFiniteTransfer.lean](CHFiniteTransfer.lean) takes a uniform bound as an explicit premise. The [separate proof](../supplements/ch96a/Finite.lean) imports Anders Houlberg's theorem. Run `bash supplements/ch96a/check.sh` at the repository root to check it with Lean 4.36.0. This supplement is outside the default 4.37.1 build.

### Three parts

- [CHFullDegree.lean](CHFullDegree.lean) proves `CH.triangle_three_expanding_all` and `CH.triangle_three_prime_all` for every common degree. [CHPrime.lean](CHPrime.lean) gives the prime-order expansion lemma. [CHNonExpanding.lean](CHNonExpanding.lean) verifies a composite-order obstruction to automatic expansion.
- [CHIsolated.lean](CHIsolated.lean) excludes simultaneous violations of the incoming bound on certain pairs. [CHMissing.lean](CHMissing.lean) and [CHMissingOut.lean](CHMissingOut.lean) bound the two sums. [CHDenseMatch.lean](CHDenseMatch.lean) supplies the Hall matching and the lower bound for their sum.
- [CHQuarter.lean](CHQuarter.lean) contains the earlier special case $`4r\le m+2`$ and the witness lemma used by the stronger theorem. [CHContact.lean](CHContact.lean) proves a sufficient criterion under an additional assumption at vertices that miss a part.
- [CHOpposite.lean](CHOpposite.lean) shows why one direction of each pair obeys the incoming bound. [CHPair.lean](CHPair.lean) and [CHRow.lean](CHRow.lean) bound the same total in opposite directions. [CHTight.lean](CHTight.lean) proves the resulting equalities and combines the counts in [CHRectangle.lean](CHRectangle.lean) and [CHCyclicBound.lean](CHCyclicBound.lean).
- [CHStrict.lean](CHStrict.lean) forces a strict deficit at a predecessor. [CHClash.lean](CHClash.lean) rules out two large neighborhoods inside a part after a vertex has been excluded.
- [CHSingleton.lean](CHSingleton.lean) proves `CH.triangle_singleton` and `CH.triangle_two_extra` for two tight transitive parts and a remainder of size one or two. It uses [CHBalance.lean](CHBalance.lean) and does not require the second-neighborhood theorem.
- [CHBalance.lean](CHBalance.lean) sums the local degree inequalities. [CHThreeBalance.lean](CHThreeBalance.lean) proves the triangle results under lower bounds on individual destinations. [CHCeiling.lean](CHCeiling.lean) derives them from upper bounds in the three-part case.

### Second neighborhoods

This is an independent formalization of the [OpenAI reduction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/173.md) and the [extension argument of Bourneuf, Charbit, Coulomb and Thomassé](https://arxiv.org/abs/2611.32872).

- [CHReduction.lean](CHReduction.lean) passes from singleton failures to failures for proper nonempty sets. [CHResidual.lean](CHResidual.lean) builds oriented extensions and residuals. [CHSaturate.lean](CHSaturate.lean) selects minimizing extensions.
- [CHMatching.lean](CHMatching.lean) obtains distinct representatives by Hall's theorem. [CHTournament.lean](CHTournament.lean) gives the base case of the induction in [CHPotential.lean](CHPotential.lean).
- [CHSeymour.lean](CHSeymour.lean) proves `CH.seymour` for every nonempty oriented graph. [CHRegular.lean](CHRegular.lean) takes a second-neighborhood witness as an explicit input. [CHThreeBalance.lean](CHThreeBalance.lean) supplies it and proves `CH.triangle_semidegree` and `CH.triangle_capped`.

### Earlier partition results

- [CHBase.lean](CHBase.lean) defines oriented graphs on finite sets, induced transitivity and counting lemmas.
- [CHAtom.lean](CHAtom.lean) builds a partition from minimum boundaries. [CHBound.lean](CHBound.lean) proves the transitive case and internal expansion. [CHCut.lean](CHCut.lean) proves the separation inequality.
- [CHParts.lean](CHParts.lean) contains `CH.triangle_two_parts` and the tests for a single transitive part, including the degree sequence, grouped bounds and exceptions.
- [CHRoute.lean](CHRoute.lean) bounds the cycle length. [CHThree.lean](CHThree.lean) handles three cyclic parts. [CHFlow.lean](CHFlow.lean) proves `CH.triangle_of_destinations` with one designated destination per part.
- [CHExample.lean](CHExample.lean) constructs the three-layer family. [CHTriangles.lean](CHTriangles.lean) classifies every triangle. [CHSharp.lean](CHSharp.lean) checks the degrees and equality in the numerical test.
- [CHCount.lean](CHCount.lean) transfers the degree condition to the indices. [CHHigh.lean](CHHigh.lean) handles opposite marked directions. [CHLift.lean](CHLift.lean) proves the reduction and both distributed-degree corollaries without relying on an unproved instance of the conjecture.
- [CHSpreadExample.lean](CHSpreadExample.lean) proves growth under consecutive translations. [CHApply.lean](CHApply.lean) applies the three-part corollary to the full example family.

### Reproduction

From the repository root, with a sibling Mathlib v4.37.1 checkout at the pinned commit and its cache present, run the following to compile all modules, inspect axiom reports and replay the proofs.

```bash
MATH_DIR="$PWD"
cd ../mathlib4
lake env python3 -I "$MATH_DIR/verify_lean.py"
```

## Tensor rank

- [Unscaled.lean](Unscaled.lean) proves the unscaled rational diagonal theorem and the seven- and fifteen-term XOR corollaries. It combines [integer inputs](UniformBlocks.lean), [output rounding](NoScaleCore.lean), [the construction](NoScaleBase.lean) and the existing lower bounds.
- [CenteredBounds.lean](CenteredBounds.lean) certifies the centered nodes and entry estimates under explicit hypotheses. [RankCertificate.lean](RankCertificate.lean) proves a general border-rank test. [GridPenalty.lean](GridPenalty.lean) proves a precision lower bound for a fixed Walsh projection.
- [WeightedSuffices.lean](WeightedSuffices.lean) and [WeightedMinimal.lean](WeightedMinimal.lean) prove attainability and divisibility of the minimum scale for dyadic nodes.
- `RankSavingWeighted.lean` proves the divisibility constraints for weighted Walsh interpolation.
- `RankSavingFour.lean` constructs a four-bit XOR approximation with fifteen products.
- `OLS3Upper.lean` and `OLS3ComplexUpper.lean` verify the six-term construction.
- `OLSPfaffian.lean`, `OLSPfaffianRat.lean` and `OLSTerminal.lean` verify identities and the final 48 inputs. Enumeration completeness and the rank-to-slice reduction remain open in Lean.

The checker builds this directory and the existing root modules together in a fresh directory. The five OLS3 sources are taken unchanged from [the archived certificate](../OLS3-Verification.zip).

[Q31 closure arithmetic](../supplements/yeo-rank-drops/VERIFICATION.md#q31-closure) adds four exact integer comparison theorems. Combined pinned replay: 32 modules and 252 theorem objects; final matrix proof remains written.

[General polynomial transfer kernel](../supplements/yeo-rank-drops/high-precision-lean/TorsionKernel.lean) establishes the explicit integer matrix/vector witness and correction commutation, as a verified building block. Final separate replay: 33 modules, 256 theorem objects.

[Integral projection energy](../supplements/yeo-rank-drops/high-precision-lean/ProjectionRemoval.lean) proves a concrete matrix identity; the combined replay of that release comprised 34 modules and 260 theorem objects. [TransposeTorsion.lean](../supplements/yeo-rank-drops/high-precision-lean/TransposeTorsion.lean) now verifies the actual integer-matrix kernel and transfer identity for the noncommuting transpose left multiplier. That release comprised 35 modules and 266 distinct theorem objects. [StackedVolume.lean](../supplements/yeo-rank-drops/high-precision-lean/StackedVolume.lean) now proves the scalar logarithmic bound using the elementary log tangent; the combined replay comprises 36 modules and 267 distinct theorem objects, not the complete general conjecture.

[BernoulliKL.lean](../supplements/yeo-rank-drops/high-precision-lean/BernoulliKL.lean) was separately compiled twice under pinned Lean 4.34.1, including recovery from durable source. It verifies nonnegativity and ordered-interval monotonicity of the Bernoulli KL function used by the joint-volume proof. Combined replay of this additional module was interrupted; the 36-module count is unchanged.
