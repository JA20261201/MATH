import Lake
open Lake DSL

package oaCertXiv where
  leanOptions := #[⟨`warningAsError, true⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"

@[default_target]
lean_lib OAProof where
  srcDir := "current"
  roots := #[`Challenge, `ModErrors, `ModThreeBlock, `ModThreeRigidity, `ModThreeSteps, `OAEnergy, `OAEnergyThree, `OAGeneralCuts, `OAGeneralPairBound, `OAGeneralRigidity, `OAK2FinitePatterns, `OAK2Transfer, `OASmallPairBound, `OAThree, `OAThreeClosure, `OAThreeComplete, `OAThreeModClosure, `OLS3Application, `Solution, `ThreeBlock, `ThreeRigidity, `ThreeSteps, `TwoErrors]
