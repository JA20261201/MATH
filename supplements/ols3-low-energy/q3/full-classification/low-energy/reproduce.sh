#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"; export LC_ALL=C
g++ -O3 -std=c++17 -Wall -Wextra -Werror cover8.cpp -o cover8
g++ -O3 -std=c++17 -Wall -Wextra -Werror coefficients8.cpp -o coefficients8
./cover8 >supports8.unsorted 2>cover8.actual
sort supports8.unsorted >supports8
echo '3b35a5364f6aa9665bfdbdbeadcb3b4b057501ac8b191b2f5dde5f6b7ee912a5  supports8' | sha256sum -c
./coefficients8 <supports8 >left8 2>coefficients8.actual
diff <(grep -E '^(total|left)' coefficients8.log) <(grep -E '^(total|left)' coefficients8.actual)
python3 -B final_contradictions.py
sha256sum -c certificate-hashes
