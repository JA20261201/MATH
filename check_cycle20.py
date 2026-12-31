"""Replay the Cycle20 finite arithmetic diagnostics. Not an end-to-end proof."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit('Cycle20 requires assertions.')
root = Path(__file__).resolve().parent
base = root / 'supplements/oa-cut-rigidity'
for script in ('check_weighted_ternary_pencil.py','check_cycle20_q2.py','check_cycle20_four_slot.py','check_cycle20_truncated.py'):
    subprocess.run([sys.executable, '-I', str(base / script)], check=True)
subprocess.run([sys.executable, '-I', str(root / 'supplements/yeo-rank-drops/check_cycle20_jordan_height.py')], check=True)
