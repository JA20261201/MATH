#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
python3 -B replay/verify_witnesses.py
python3 -B -c 'assert all(108**k < 2**60 * k**k for k in range(1,55)); print("Pencil Hadamard bound: every nonzero minor below 2^30")'
g++ -O2 -std=c++17 -Wall -Wextra puncture_all.cpp -o puncture_all
./puncture_all
python3 -B test_puncture.py
cd replay
g++ -O3 -std=c++17 -Wall -Wextra -fopenmp scan.cpp -o scan
g++ -O3 -std=c++17 -Wall -Wextra layers.cpp -o layers
OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" ./scan
sort universal.unsorted >universal
sort up-supports.unsorted >up-supports
sha256sum -c <<'HASH'
951b77ab9e0016495559d075e13b2cf42e7c0a256ff989e526f8032d819341e3  universal
36c0dff7422c75cffed3bed72b003a4c575bf042108a41d7c4e114dd44ae3781  up-supports
HASH
./layers <universal
