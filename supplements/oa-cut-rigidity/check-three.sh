#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd -- "$(dirname -- "$0")" && pwd)"
MATHLIB="$(cd -- "${1:?Usage: ./check-three.sh /path/to/mathlib4}" && pwd)"
PIN=c44e0c8ee63ca166450922a373c7409c5d26b00b
test "$(git -C "$MATHLIB" rev-parse HEAD)" = "$PIN" || { echo "Wrong Mathlib commit; require $PIN" >&2; exit 1; }
lean --version | grep -F "version 4.19.0"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$HERE/source/"*.lean "$HERE/supplemental/"*.lean "$TMP/"
cd "$MATHLIB"
export LEAN_PATH="$TMP:$(lake env printenv LEAN_PATH)"
printf 'Mathlib commit: %s\n' "$PIN"
for mod in OAGeneralCuts ModErrors OAEnergy OAGeneralRigidity OLS3Application TwoErrors ThreeSteps ThreeBlock ThreeRigidity OAEnergyThree OAGeneralPairBound OASmallPairBound OAThree OAThreeClosure ModThreeSteps ModThreeBlock ModThreeRigidity OAThreeModClosure OAK2FinitePatterns OAK2Transfer OAThreeComplete; do
  echo "== $mod =="
  lean -DwarningAsError=true --root="$TMP" -o "$TMP/$mod.olean" "$TMP/$mod.lean"
done
echo "ALL LISTED MODULES COMPILED"
