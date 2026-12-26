"""Replay the OA cycle 9 finite certificates under the root exact CI job.

These are exact finite computations, not a Lean proof of the rank reduction.
"""
from pathlib import Path
import json
import subprocess
import sys

if not __debug__:
    raise SystemExit("Verification requires Python without -O/-OO; assertions are disabled.")

evidence = Path(__file__).resolve().parent / "supplements/oa-cut-rigidity/new-evidence"
subprocess.run([sys.executable, "-I", "check_ternary_third_loss.py"],
               cwd=evidence, check=True)
js = '''
import {result} from "./check_ternary_third_loss.mjs";
import {components} from "./check_weighted_fold_graph.mjs";
console.log(JSON.stringify({result, components}));
'''
data = json.loads(subprocess.check_output(
    ["node", "--input-type=module", "-e", js], cwd=evidence, text=True))
expected = {"1333": 24, "2223": 72, "2333": 72}
assert data["result"] == {"total": 85320, "passed": expected, "rejected": expected}
components = data["components"]
words = [word for comp in components for word in comp["words"]]
assert len(words) == len(set(words)) == 27
assert sorted(len(c["words"]) for c in components if not c["cycles"]) == [1, 1, 1, 6]
cyclic = [c for c in components if c["cycles"]]
assert len(cyclic) == 6
assert all(len(c["words"]) == 3 and c["cycles"] in ([3], [-3]) for c in cyclic)
print("OA cycle 9: both support checkers and weighted fold graph replay passed.")
