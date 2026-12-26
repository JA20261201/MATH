#!/usr/bin/env bash
# Run in a fresh checkout of the pinned Mathlib, with its dependency cache prepared.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
ML=$(cd "${1:?supply the Mathlib v4.37.1 checkout}" && pwd)
PIN=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
[[ $(git -C "$ML" rev-parse HEAD) == "$PIN" ]]
[[ $(cat "$ML/lean-toolchain") == 'leanprover/lean4:v4.37.1' ]]
lean --version | grep -F 'version 4.37.1'
TMP=$(mktemp -d); trap 'rm -rf -- "$TMP"' EXIT
cd "$ML"
if [[ ${FETCH_CACHE:-0} == 1 ]]; then
  mapfile -t imports < <(awk '/^import Mathlib\./ { print $2 }' "$HERE"/current/*.lean "$HERE"/examples/*.lean | LC_ALL=C sort -u)
  lake exe cache get "${imports[@]}"
fi
export LEAN_PATH="$TMP:$(lake env printenv LEAN_PATH)"
# CanonicalCover depends on the root certificate; rebuild the exact shared source.
lean -DwarningAsError=true --root="$HERE/../../../lean" -o "$TMP/OA9ThirdLossFinite.olean" "$HERE/../../../lean/OA9ThirdLossFinite.lean"
# Kernel-check the complete Solution environment and audit actual declared results.
for mod in Challenge OAGeneralCuts ModErrors OAEnergy OAGeneralRigidity OLS3Application TwoErrors ThreeSteps ThreeBlock ThreeRigidity OAEnergyThree OAGeneralPairBound OASmallPairBound OAThree OAThreeClosure ModThreeSteps ModThreeBlock ModThreeRigidity OAThreeModClosure OAK2FinitePatterns OAK2Transfer OAThreeComplete HighDistance HighDistanceAveraging ShadowBound ShadowAveraging SpectrumMatrix HighDistanceWitness HighDistanceSpectrum PlotkinBound RefinedPlotkin ShadowWeight ShadowFibers ListShadowIncidence ListShadowSpectrum FixedAlphabetCriterion VisibilityMean RefinedListShadow NoThreeWalkMatrix NoThreeWalkAfterDeletion LongJoinBound LongJoinAverage LongJoinCentral LongWalk LongWalkSpectrum LongJoinEnergy LongJoinPrune LongJoinExact LowCongruenceWitness MarkerSplit ShortCluster NoTwoWalkMatrix SymmetryEnergy SupportRank MatchedMatrixLimitation MatchedFullOALimitation MatchedManyOALimitation CompositeMatchedWitness MediumJoinAverage MediumJoinPrune MediumJoinEnergy MediumJoinExact MediumJoinConditioned MediumJoinConditionedExact MatchedLayerWitness FourierMatchedWitness FourierThirdWitness GeneralEnergyLower MatchedEnergyExact IntermediateFixedWitness IntermediateFixedFourierWitness SignedCover CanonicalCover CanonicalGrid Solution; do
  printf 'Compiling %s\n' "$mod"
  lean -DwarningAsError=true --root="$HERE/current" -o "$TMP/$mod.olean" "$HERE/current/$mod.lean" | tee "$TMP/$mod.log"
done
python3 -I "$HERE/audit.py" "$TMP"
leanchecker -v Solution
if [[ ${EXTRA_CHECKS:-0} == 1 ]]; then
  bash "$HERE/kernel-all.sh"
  lean -DwarningAsError=true --root="$HERE/examples" "$HERE/examples/ExactnessCheck.lean"
  lean -DwarningAsError=true --root="$HERE/examples" "$HERE/examples/NonFull.lean"
  lean -DwarningAsError=true --root="$HERE/examples" -o "$TMP/RefinedListExample.olean" "$HERE/examples/RefinedListExample.lean"
  leanchecker -v RefinedListExample
fi
printf 'Verified OA problem/solution package on Mathlib %s\n' "$PIN"
