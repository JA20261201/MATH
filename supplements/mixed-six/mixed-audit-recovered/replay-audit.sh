#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
c++ -std=c++17 -O3 "$source_dir/exhaust.cpp" -o "$t/exhaust"
c++ -std=c++17 -O3 "$source_dir/all.cpp" -o "$t/all"
c++ -std=c++17 -O3 regen.cpp -o "$t/regen"
c++ -std=c++17 -O3 components.cpp -o "$t/components"
c++ -std=c++17 -O3 assemble_positive.cpp -o "$t/assemble"
"$t/exhaust" 1 7 "$t/comp" > "$t/census1.log" & a=$!
"$t/exhaust" 8 8 "$t/comp" > "$t/census8.log" & b=$!
"$t/exhaust" 9 9 "$t/comp" > "$t/census9.log" & c=$!
wait "$a";wait "$b";wait "$c"
"$t/all" "$t/comp" > "$t/all.log"
cmp "$source_dir/all.log" "$t/all.log"
python3 counts.py "$t/census1.log" "$t/census8.log" "$t/census9.log" > "$t/counts.log"
cmp counts.log "$t/counts.log"
"$t/regen" "$t/comp" 1 7 > "$t/regen1.log" & a=$!
"$t/regen" "$t/comp" 8 8 > "$t/regen8.log" & b=$!
"$t/regen" "$t/comp" 9 9 > "$t/regen9.log" & c=$!
"$t/components" "$t/comp" > "$t/components.log" & d=$!
"$t/assemble" "$t/comp" "$t/all.log" > "$t/assemble.log"
wait "$a";wait "$b";wait "$c";wait "$d"
python3 repeated.py > "$t/repeated.log"
for n in regen1 regen8 regen9 components assemble repeated; do cmp "$n.log" "$t/$n.log";done
echo 'Recovered independent audit replay PASS.'
