#!/usr/bin/env bash
# Run with pinned Mathlib 4.37.1 built and visible on LEAN_PATH,
# e.g. using its Lake environment. No finite search or native_decide.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
export LEAN_PATH="$here${LEAN_PATH:+:$LEAN_PATH}"
cd "$here"
lean --version
for m in TernaryEnergy TernarySmallDet TernaryMinor TernaryMatrixBridge TernaryFourFactor; do
  echo "=== $m ==="
  lean -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
