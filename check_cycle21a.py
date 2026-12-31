"""Replay Cycle21A's finite arithmetic diagnostics, not a full proof."""
from pathlib import Path
import subprocess
import sys
if not __debug__:
    raise SystemExit("Cycle21A requires assertions.")
root = Path(__file__).resolve().parent
subprocess.run([sys.executable, "-I", str(root / "supplements/oa-cut-rigidity/check_weighted_crt.py")], check=True)
