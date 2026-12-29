#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B verify_q3.py
if [[ ${1:-} == --lean ]]; then
  export LEAN_PATH="$PWD"
  lean --version
  lean --root=. -j1 -DwarningAsError=true -o OLS3TernaryCubic.olean OLS3TernaryCubic.lean
  leanchecker -v OLS3TernaryCubic
fi
