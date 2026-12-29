#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; export LC_ALL=C
# Full fresh replay, including the independently complete E<=8 branch and
# the elementary fixed ternary witness which supplies actual attainability.
if [[ ${1:-} != --reuse-low ]]; then bash low-energy/reproduce.sh; fi
echo '3b35a5364f6aa9665bfdbdbeadcb3b4b057501ac8b191b2f5dde5f6b7ee912a5  low-energy/supports8' | sha256sum -c
python3 -B witness/verify_q3.py
python3 -B verify_attainment.py
g++ -O3 -std=c++17 -Wall -Wextra -Werror -fopenmp cover9.cpp -o cover9
g++ -O3 -std=c++17 -Wall -Wextra -Werror coefficients9.cpp -o coefficients9
g++ -O3 -std=c++17 -Wall -Wextra -Werror high_cross.cpp -o high_cross
OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" ./cover9 >nine-units.unsorted 2>cover9.actual
sort nine-units.unsorted >nine-units
{ grep '^6 ' low-energy/supports8; cat nine-units; } | sort >weighted9
./coefficients9 <weighted9 >left9 2>coefficients9.actual
python3 -B final9.py
{ cat low-energy/supports8; cat nine-units; } | ./high_cross >high_all 2>high_cross.actual
sort high_all >high_all.sorted
sha256sum -c certificate-hashes
