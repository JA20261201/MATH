#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd -- "$(dirname -- "$0")" && pwd)"
BASE="$(dirname "$HERE")"
PROJECT="$(cd -- "${1:?Usage: replay.sh /path/to/verified/Yeo/project}" && pwd)"
cd "$PROJECT"
lean --version
test "$(git -C "$PROJECT/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
echo 'Mathlib: d13f23b723b8a846827a245b89c10fc7d3f11612'
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$BASE"/src/*.lean "$HERE"/HighPrecision*.lean "$HERE"/TorsionScalar.lean "$HERE"/TerminalScalar.lean "$HERE"/Q31Arithmetic.lean "$HERE"/TorsionKernel.lean "$HERE"/ProjectionRemoval.lean "$HERE"/TransposeTorsion.lean "$HERE"/StackedVolume.lean "$TMP/"
export LEAN_PATH="$TMP:$(lake env printenv LEAN_PATH)"
while read -r m; do
  echo "=== $m ==="
  lean -DwarningAsError=true --root="$TMP" -o "$TMP/$m.olean" "$TMP/$m.lean"
done < <(cat "$BASE/order.txt"; printf '%s\n' HighPrecisionStrict HighPrecisionScalar HighPrecisionConstants HighPrecisionFiniteFilter TorsionScalar TerminalScalar Q31Arithmetic TorsionKernel ProjectionRemoval TransposeTorsion StackedVolume)
echo ALL_36_MODULES_COMPILED
lean --run "$HERE/KernelReplay.lean"
