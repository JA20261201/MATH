#!/usr/bin/env bash
# Specify LEAN_BIN=/path/to/lean-4.37.1/bin if lean and leanchecker are not on PATH.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
if [[ -n "${LEAN_BIN:-}" ]]; then export PATH="$LEAN_BIN:$PATH"; fi
cd "$here/lean"
export LEAN_PATH="$PWD"
lean --version
if (( $# == 0 )); then set -- OARepeatedSlot OA27 SixPairUnit; fi
for m in "$@"; do
  echo "====== $m ======"
  lean -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker "$m"
  echo "$m: compiler and checker passed"
done
