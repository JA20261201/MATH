#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
cd "$work"
cxx=${CXX:-c++}
"$cxx" -std=c++17 -O3 "$src/exhaust.cpp" -o exhaust
"$cxx" -std=c++17 -O3 "$src/assemble.cpp" -o assemble
"$cxx" -std=c++17 -O3 "$src/all_labels.cpp" -o all_labels
./exhaust 1 9 comp >census.log
cmp census.log "$src/census.log"
./assemble comp >complete.txt
cmp complete.txt "$src/complete.txt"
grep '^FORM' complete.txt >forms.txt
cmp forms.txt "$src/forms.txt"
./all_labels forms.txt >all-labels.txt
cmp all-labels.txt "$src/all-labels.txt"
python3 "$src/witness.py" >witness.txt
cmp witness.txt "$src/witness.txt"
cat all-labels.txt witness.txt
printf 'PASS; replay files in %s\n' "$work"
