#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
# For a fresh extraction, generate the whole baseline support file.
# --cached reuses that file only after checking its exact hash.
if [[ ${1:-} != --cached ]]; then bash baseline/reproduce.sh; fi
echo '951b77ab9e0016495559d075e13b2cf42e7c0a256ff989e526f8032d819341e3  baseline/replay/universal' | sha256sum -c
for n in make_high coeff_all six_candidates; do g++ -O3 -std=c++17 -Wall -Wextra "$n.cpp" -o "$n"; done
./make_high <baseline/replay/universal >high.inputs
sort high.inputs | sha256sum | grep '^5a558dd0236d9652d77d3789d9b7170cd99ca805161812c51ef2cf332ef1f06c '
./coeff_all <high.inputs >coeff_large.txt 2>coeff_replayed.log
diff <(grep -E '^(rows|gcd)' coeff_summary.log) <(grep -E '^(rows|gcd)' coeff_replayed.log)
sort coeff_large.txt | sha256sum | grep '^0ce5636c4bf28ed1ebefbf709ff49e8607f9d909e8cda9f536c514376585f021 '
./six_candidates <coeff_large.txt >six_remaining 2>six_replayed.log
diff six_candidates.log six_replayed.log
test ! -s six_remaining
echo 'All-integer Q >= 4 extension passed.'
