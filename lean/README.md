# Lean proofs

[Verification guide](../FORMAL-VERIFICATION.md) · [Repository](../README.md)

## Directed triangles

[English paper](../CH-Partitions.md) · [中文论文](../CH-Partitions.zh-CN.md) · [Verification](../FORMAL-VERIFICATION.md#directed-triangles)

The statements concern the triangle case of Caccetta–Häggkvist. They cover two transitive parts with arbitrary cross arcs and two conditional extensions to any finite number of transitive parts. The unrestricted conjecture is outside their scope.

- [CHBase.lean](CHBase.lean) defines oriented graphs on finite sets, induced transitivity and counting lemmas.
- [CHAtom.lean](CHAtom.lean) builds a partition from minimum boundaries. [CHBound.lean](CHBound.lean) proves the transitive case and internal expansion. [CHCut.lean](CHCut.lean) proves the separation inequality.
- [CHParts.lean](CHParts.lean) contains `CH.triangle_two_parts` and the tests for a single transitive part, including the degree sequence, grouped bounds and exceptions.
- [CHRoute.lean](CHRoute.lean) bounds the cycle length. [CHThree.lean](CHThree.lean) handles three cyclic parts. [CHFlow.lean](CHFlow.lean) proves `CH.triangle_of_destinations` with one designated destination per part.
- [CHExample.lean](CHExample.lean) constructs the three-layer family. [CHTriangles.lean](CHTriangles.lean) classifies every triangle. [CHSharp.lean](CHSharp.lean) checks the degrees and equality in the numerical test.
- [CHCount.lean](CHCount.lean) transfers the degree condition to the indices. [CHHigh.lean](CHHigh.lean) handles opposite marked directions. [CHLift.lean](CHLift.lean) proves the reduction and both distributed-degree corollaries without relying on an unproved instance of the conjecture.
- [CHSpreadExample.lean](CHSpreadExample.lean) proves growth under consecutive translations. [CHApply.lean](CHApply.lean) applies the three-part corollary to the full example family.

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
