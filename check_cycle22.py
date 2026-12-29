#!/usr/bin/env python3
"""Quick root CI diagnostics for Cycle 22. Heavy exhaustive replays opt in via --full.
These checks are not the written proofs or end-to-end Lean formalization.
"""
from pathlib import Path
import argparse
import subprocess
import sys

root=Path(__file__).resolve().parent
s=root/'supplements'
a=argparse.ArgumentParser();a.add_argument('--full',action='store_true');opts=a.parse_args()
def run(folder,script,*args):
    print(f'Checking {folder}/{script}',flush=True)
    subprocess.run([sys.executable,'-IB',str(s/folder/script),*args],cwd=s/folder,check=True)
run('ols3-threshold','replay/verify_witnesses.py')
run('ols3-threshold/q3','verify_q3.py')
run('ols3-threshold/q3/independent-review','Q3-check.py')
run('modular-pencils','check_modular_pencils.py')
run('modular-pencils','check_zero_diagonal.py')
run('modular-pencils','check_zero_crt.py')
run('critical-five-node','check_hankel.py')
run('full-oa','oa/check_six_pair.py')
run('shifted-cokernel','check_nine.py')
run('mixed-ols3/partial','Q4-Exact-Witness.py')
run('mixed-ols3/four-bit','witness.py')
run('klein-rank-classes','verify_klein.py',*(() if opts.full else ('--quick',)))
if opts.full:
    run('full-oa','oa/check_full_oa.py')
    subprocess.run(['bash',str(s/'ols3-threshold/all-moduli/replay_all.sh')],cwd=s/'ols3-threshold/all-moduli',check=True)
    for folder in ('mixed-ols3/four-bit','mixed-ols3/partial'):
        subprocess.run(['bash',str(s/folder/'replay.sh')],cwd=s/folder,check=True)
print('Cycle22 arithmetic checks passed; scope limited to the above diagnostics.')
