#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
test -s high.inputs || { echo 'Run replay_all.sh first.' >&2; exit 1; }
for n in all_odd_local away23 ternary_local six; do g++ -O3 -std=c++17 -Wall -Wextra "$n.cpp" -o "$n"; done
./all_odd_local <high.inputs >all_odd_unresolved.txt 2>odd_replayed.log
test "$(wc -l <all_odd_unresolved.txt)" -eq 15305
./away23 <all_odd_unresolved.txt >away23_unresolved.txt 2>away23_replayed.log
test ! -s away23_unresolved.txt
./ternary_local <all_odd_unresolved.txt 2>ternary_replayed.log
diff <(tail -4 ternary.log) <(tail -4 ternary_replayed.log)
# nine_minors.json refers to explicit input arrays, independent of enumeration order.
python3 - <<'PY'
from pathlib import Path
import json
def vals(s):
 v=list(map(int,s.split()))[1:]; return tuple(zip(v[::2],v[1::2]))
def neg(a): return tuple((i,-v) for i,v in a)
objects={tuple(sorted((int(i),v) for i,v in c['R'].items())) for c in json.loads(Path('nine_minors.json').read_text())}
hi=set(map(vals,Path('ternary_high_unresolved.txt').read_text().splitlines()))
lo=set(map(vals,Path('ternary_one_unresolved.txt').read_text().splitlines()))
assert len(objects)==9 and objects==hi and lo==hi|set(map(neg,hi))
PY
python3 verify_nine.py
./six <ternary_high_unresolved.txt >six_detail
python3 - <<'PY'
from pathlib import Path
for s in Path('six_detail').read_text().splitlines():
 v=s.split(); assert max(map(int,v[4:7]))>5 or max(map(int,v[8:]))>40
assert len(Path('six_detail').read_text().splitlines())==18
PY
echo 'Second prime-local pencil and nine direct determinant certificates passed.'
