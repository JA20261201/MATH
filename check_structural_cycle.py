"""Replay supporting exact examples and check links of the structural research notes.
These checks do not certify their universal mathematical arguments.
"""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    'supplements/unscaled-rank-saving/check_cyclic_symmetry_example.py',
    'supplements/oa-cut-rigidity/new-evidence/check_characteristic_onset.py',
    'supplements/yeo-rank-drops/check_prime_to_d_torsion.py',
    'supplements/yeo-rank-drops/check_qr_chord.py',
    'supplements/yeo-rank-drops/check_nilpotent_profile.py',
    'supplements/yeo-rank-drops/check_two_sided_height.py',
    'supplements/unscaled-rank-saving/check_inverse_orbit.py',
    'supplements/yeo-rank-drops/check_gluing_smith.py',
    'supplements/yeo-rank-drops/check_schur_surplus.py',
    'supplements/yeo-rank-drops/check_rank_budget.py',
    'supplements/oa-cut-rigidity/check-signed-regroupings.py',
    'supplements/oa-cut-rigidity/check-fusion.py',
    'supplements/oa-cut-rigidity/check-spectator-tail.py',
    'supplements/oa-cut-rigidity/check_signed_f3.py',
)
NOTES = (
    'supplements/unscaled-rank-saving/Critical-Symmetry-Breaking.md',
    'supplements/unscaled-rank-saving/Adaptive-Star-Factorial-Criterion.md',
    'supplements/oa-cut-rigidity/Characteristic-Onset.md',
    'supplements/yeo-rank-drops/Sharp-Prime-to-d-Torsion.md',
    'supplements/yeo-rank-drops/Spectral-Free-Transfer.md',
    'supplements/yeo-rank-drops/Aligned-Cokernel-Lattice-Defect.md',
    'supplements/yeo-rank-drops/Two-Exponent-QR-Transfer.md',
    'supplements/yeo-rank-drops/Nilpotent-Profile-Torsion.md',
    'supplements/yeo-rank-drops/Direct-Schur-Torsion.md',
    'supplements/unscaled-rank-saving/Critical-Cofactor-Certificate.md',
    'supplements/yeo-rank-drops/Two-Sided-Height-Transfer.md',
    'supplements/yeo-rank-drops/Exact-Gluing-Transfer.md',
    'supplements/unscaled-rank-saving/Inverse-Orbit-Cyclic-Certificate.md',
    'supplements/oa-cut-rigidity/Even-Characteristic-Onset.md',
    'supplements/oa-cut-rigidity/Odd-Characteristic-Cut-Onset.md',
    'supplements/oa-cut-rigidity/Odd-Characteristic-Global-Tail.md',
    'supplements/oa-cut-rigidity/Odd-Characteristic-Prime-Tail.md',
    'supplements/yeo-rank-drops/Schur-Surplus.md',
    'supplements/yeo-rank-drops/Gluing-Smith-Envelope.md',
    'supplements/yeo-rank-drops/Rank-Budget-Counterexample.md',
    'supplements/oa-cut-rigidity/Polynomial-Lift-Stabilization.md',
    'supplements/oa-cut-rigidity/Signed-Swap-Regrouping.md',
    'supplements/oa-cut-rigidity/Subfield-Completion-Barrier.md',
    'supplements/oa-cut-rigidity/Two-Regular-Koszul-Ceiling.md',
    'supplements/oa-cut-rigidity/Binary-Matrix-Multiplication-Tail.md',
    'supplements/oa-cut-rigidity/Same-Symbol-Spectators.md',
    'supplements/oa-cut-rigidity/Ternary-Prolongation-Obstruction.md',
)

if __name__ == '__main__':
    for path in SCRIPTS:
        subprocess.run([sys.executable, '-I', str(ROOT/path)], check=True)
    subprocess.run(['node', str(ROOT/'supplements/yeo-rank-drops/check_glue.js')], check=True)
    for path in ('check-even-onset.js', 'check-odd-onset.js', 'check-odd-tail.js', 'check-prime-tail.js', 'check-binary-tail.js'):
        subprocess.run(['node', str(ROOT/'supplements/oa-cut-rigidity'/path)], check=True)
    # -I excludes the script directory from sys.path, so load our known checker explicitly.
    import importlib.util
    spec = importlib.util.spec_from_file_location('check_docs', ROOT/'check_docs.py')
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    links = []
    formulas = sum(checker.scan(ROOT/path, links)[1] for path in NOTES)
    for where, target, anchor in links:
        if not target.is_relative_to(ROOT) or not target.exists():
            raise ValueError(f'{where}: missing or invalid link {target}')
    print(f'Checked {len(NOTES)} research notes, {len(links)} local links and {formulas} math blocks.')
