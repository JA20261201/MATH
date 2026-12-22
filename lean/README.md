# Lean proofs

[Verification guide](../FORMAL-VERIFICATION.md) · [Repository](../README.md)

- [Unscaled.lean](Unscaled.lean) proves the unscaled rational diagonal theorem and the seven- and fifteen-term XOR corollaries. It combines [integer inputs](UniformBlocks.lean), [output rounding](NoScaleCore.lean), [the construction](NoScaleBase.lean) and the existing lower bounds.
- [CenteredBounds.lean](CenteredBounds.lean) certifies the centered nodes and entry estimates under explicit hypotheses. [RankCertificate.lean](RankCertificate.lean) proves a general border-rank test. [GridPenalty.lean](GridPenalty.lean) proves a precision lower bound for a fixed Walsh projection.
- [WeightedSuffices.lean](WeightedSuffices.lean) and [WeightedMinimal.lean](WeightedMinimal.lean) prove attainability and divisibility of the minimum scale for dyadic nodes.
- `RankSavingWeighted.lean` proves the divisibility constraints for weighted Walsh interpolation.
- `RankSavingFour.lean` constructs a four-bit XOR approximation with fifteen products.
- `OLS3Upper.lean` and `OLS3ComplexUpper.lean` verify the six-term construction.
- `OLSPfaffian.lean`, `OLSPfaffianRat.lean` and `OLSTerminal.lean` verify identities and the final 48 inputs. Enumeration completeness and the rank-to-slice reduction remain open in Lean.

The checker builds this directory and the existing root modules together in a fresh directory. The five OLS3 sources are taken unchanged from [the archived certificate](../OLS3-Verification.zip).
