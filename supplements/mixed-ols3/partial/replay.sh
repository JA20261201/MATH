#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
cd "$work"
node "$src/check_seven_supports.js" --supports >js-seven.txt
cmp js-seven.txt "$src/reference/js-seven.txt"
python3 "$src/reference/audit_support.py" --compare js-seven.txt >independent-support.txt
cmp independent-support.txt "$src/reference/independent-support.txt"
{
 python3 "$src/check_star_minors.py"
 python3 "$src/check_seven_pencil.py"
 python3 "$src/check_weighted_low_support.py"
 node "$src/check_energy8_units.js"
 python3 "$src/check_energy8_mod8_pencils.py"
} >source-replay.txt
cmp source-replay.txt "$src/reference/source-replay.txt"
{
 python3 "$src/reference/audit_pencil.py"
 python3 "$src/reference/audit_eight.py"
} >independent-pencil.txt
cmp independent-pencil.txt "$src/reference/independent-pencil.txt"
python3 "$src/reference/audit_stars.py" > independent-stars.txt
cmp independent-stars.txt "$src/reference/independent-stars.txt"
python3 "$src/Q4-Exact-Witness.py" >q4-witness.txt
cmp q4-witness.txt "$src/reference/q4-witness.txt"
cat q4-witness.txt independent-support.txt independent-stars.txt independent-pencil.txt
printf 'PASS; replay files in %s\n' "$work"
