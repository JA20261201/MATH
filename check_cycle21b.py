"""Reproduce the finite Cycle21B diagnostics (not end-to-end mathematical proofs).
Run with --full for the two potentially slower, separately logged enumerations.
"""
from pathlib import Path
import subprocess
import sys
if not __debug__:
    raise SystemExit("Cycle21B requires assertions.")
root = Path(__file__).resolve().parent
paths = [
    "supplements/group-lift/check_group_lifts.py",
    "supplements/group-lift/check_group_tangent.py",
    "supplements/group-lift/check_quaternion_exact_rank.py",
    "supplements/group-lift/check_klein_sharp_grid.py",
    "supplements/alternating-output/check_output_escape.py",
    "supplements/oa-cut-rigidity/check_single_corner.py",
]
if "--full" in sys.argv:
    paths += ["supplements/group-lift/check_klein_extremizers.py", "supplements/alternating-output/check_low_gate.py"]
for script in paths:
    subprocess.run([sys.executable, "-E", "-s", "-B", str(root / script)], check=True)
