#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
forms=$(CDPATH='' cd -- "${1:-$src/../recovery-mixed/exact}" && pwd)
work=$(mktemp -d)
cd "$work"
cxx=${CXX:-c++}
"$cxx" -std=c++17 -O3 "$src/independent.cpp" -o independent
"$cxx" -std=c++17 -O3 "$src/full_directed.cpp" -o full_directed
"$cxx" -std=c++17 -O3 "$src/crosscheck.cpp" -o crosscheck
./independent graphs >connected.log
cmp connected.log "$src/connected.log"
./independent components "$forms" >components.log
cmp components.log "$src/components.log"
./full_directed 1 9 "$forms" >directed.log
cmp directed.log "$src/directed.log"
./crosscheck "$forms/forms.txt" >crosscheck.log
cmp crosscheck.log "$src/crosscheck.log"
python3 "$src/witness.py" >witness.log
cmp witness.log "$src/witness.log"
python3 "$src/deeper.py" "$forms/forms.txt" >deeper.log
cmp deeper.log "$src/deeper.log"
python3 "$src/odd_prime.py" "$forms/forms.txt" >odd_prime.log
cmp odd_prime.log "$src/odd_prime.log"
printf 'All independent checks passed; outputs %s\n' "$work"
