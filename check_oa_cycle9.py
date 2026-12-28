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

# Finite regression checks of the two explicit single-cut construction formulas.
# The necessity and all-parameter sufficiency are proved in the written note.
blocks = 0
for d in range(2, 21):
    for Q in (*range(-20, -1), *range(2, 21)):
        if d % Q == 0:
            B = ((0, 0), (d // Q, 0))
            R = ((0, 1), (0, 0))
            cases = [(B, R)]
        else:
            cases = []
        for sigma in (-1, 1):
            if (d + sigma) % Q == 0:
                t = (d + sigma) // Q
                B = ((sigma * t, 1), (-t * t, -sigma * t))
                R = ((sigma, 0), (0, 0))
                cases.append((B, R))
        assert bool(cases) == (d % abs(Q) in {0, 1, abs(Q) - 1})
        for B, R in cases:
            M = [[d * (int(i == k) + Q * B[i][k]) + R[i][k]
                  for k in range(2)] for i in range(2)]
            assert sum(v*v for row in R for v in row) == 1
            assert M[0][0] * M[1][1] == M[0][1] * M[1][0]
            assert any(v != 0 for row in M for v in row)
            blocks += 1
print(f"Single-cut witnesses: {blocks} exact 2-by-2 boundary regression cases passed.")

subprocess.run([sys.executable, "-I", "check_matched_third_upper.py"],
               cwd=evidence, check=True)

# Exact, independent replays for the final matched third-loss and arithmetic threshold.
for script in ('check_tensor_lift_obstruction.js', 'check_integral_six_product.js', 'check_matched_third_exact_four.js'):
    subprocess.run(['node', script], cwd=evidence, check=True)
subprocess.run([sys.executable, '-I', 'check_energy5_integral.py'], cwd=evidence, check=True)

# Explicit mixed-precision CRT constructions and finite field regression.
subprocess.run(['node', 'check_mixed_precision_crt.js'], cwd=evidence, check=True)

# Independent path census, signed linear pencil and restricted-support CRT regression.
for script in ('check_partial_valuation_energy_six.js', 'check_energy_six_dense_pencil.js', 'check_support_only_crt.js'):
    subprocess.run(['node', script], cwd=evidence, check=True)

for script in ('check_energy_three_integral_pencil.js','check_arc_parameter_lattice.js'):
    subprocess.run(['node', script], cwd=evidence, check=True)

subprocess.run(['node', 'check_energy_three_independent_quotient.js'], cwd=evidence, check=True)
