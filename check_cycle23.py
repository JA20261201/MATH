#!/usr/bin/env python3
"""Fast entry checks; use per-folder replay for complete finite censuses."""
from pathlib import Path
import sys,subprocess
s=Path(__file__).resolve().parent/'supplements'/'ols3-low-energy'
def run(p):
    p=s/p;print('Checking',p.relative_to(s),flush=True);subprocess.run([sys.executable,'-IB',str(p)],cwd=p.parent,check=True)
run('q2/verify_q2e8.py')
run('two-puncture/audit_e8.py')
run('two-puncture/audit_e3.py')
run('q3/full-classification/witness/verify_q3.py')
run('q3/full-classification/verify_attainment.py')
run('uniform-quartic/verify_uniform.py')
run('uniform-quartic/independent-audit/verify_universal.py')
run('single-puncture/independent-audit/audit.py')
run('single-puncture/verify_small_energy.py')
run('single-puncture/second-audit/replay.py')
mp=s.parent/'mixed-six'/'witness.py'
print('Checking mixed-six/witness.py',flush=True);subprocess.run([sys.executable,'-IB',str(mp)],cwd=mp.parent,check=True)
print('Cycle23 recovered OLS3 quick-check PASS. Full censuses use distributed replay instructions.')
