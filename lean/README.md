# Lean proofs

[Verification guide](../FORMAL-VERIFICATION.md) · [Repository](../README.md)

- `RankSavingWeighted.lean` proves the divisibility constraints for weighted Walsh interpolation.
- `RankSavingFour.lean` constructs a four-bit XOR approximation with fifteen products.
- `OLS3Upper.lean` and `OLS3ComplexUpper.lean` verify the six-term construction.
- `OLSPfaffian.lean`, `OLSPfaffianRat.lean` and `OLSTerminal.lean` verify identities and the final 48 inputs. Enumeration completeness and the rank-to-slice reduction remain open in Lean.

The checker builds this directory and the existing root modules together in a fresh directory. The five OLS3 sources are taken unchanged from [the archived certificate](../OLS3-Verification.zip).
