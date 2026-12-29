#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
for n in quartic_linear unit_smith; do
  OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 "$n.py" > "$t/$n.log"
  cmp "$n.log" "$t/$n.log"
  echo "$n: exact replay PASS"
done
