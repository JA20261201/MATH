#!/usr/bin/env bash
set -euo pipefail
# Called after an all-source replay; expects the same LEAN_PATH to be in scope.
HERE=$(cd "$(dirname "$0")" && pwd)
for f in "$HERE"/current/*.lean; do
  mod=$(basename "$f" .lean)
  leanchecker -v "$mod"
done
printf 'ALL_CURRENT_MODULES_REPLAYED\n'
