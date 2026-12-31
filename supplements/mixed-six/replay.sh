#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
c++ -std=c++17 -O3 exhaust.cpp -o "$work/exhaust"
c++ -std=c++17 -O3 all.cpp -o "$work/all"
"$work/exhaust" 1 7 "$work/comp" > "$work/census1.log" & a=$!
"$work/exhaust" 8 8 "$work/comp" > "$work/census8.log" & b=$!
"$work/exhaust" 9 9 "$work/comp" > "$work/census9.log" & c=$!
wait "$a";wait "$b";wait "$c"
for n in 1 8 9; do cmp "census$n.log" "$work/census$n.log";done
"$work/all" "$work/comp" > "$work/all.log"
cmp all.log "$work/all.log"
python3 witness.py > "$work/witness.log"
cmp witness.log "$work/witness.log"
echo 'Recovered source clean replay PASS.'
