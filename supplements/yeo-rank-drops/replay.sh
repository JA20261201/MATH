#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd -- "$(dirname -- "$0")" && pwd)"
PROJECT="$(cd -- "${1:?Usage: replay.sh /path/to/verified/Yeo/project}" && pwd)"
cd "$PROJECT"
lean --version
test "$(git -C "$PROJECT/.lake/packages/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
echo 'Mathlib: d13f23b723b8a846827a245b89c10fc7d3f11612'
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$HERE"/src/*.lean "$TMP/"
export LEAN_PATH="$TMP:$(lake env printenv LEAN_PATH)"
while read -r module; do
  echo "=== $module ==="
  lean -DwarningAsError=true --root="$TMP" -o "$TMP/$module.olean" "$TMP/$module.lean"
done < "$HERE/order.txt"
echo ALL_LISTED_NEW_MODULES_COMPILED

lean --run "$HERE/KernelReplay.lean"
