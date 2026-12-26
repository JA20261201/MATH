"""Check canonical version, frozen package integrity, and legacy-source mapping.
This is inventory validation, not mathematical proof replay.
"""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parent
TC = 'leanprover/lean4:v4.37.1'
PIN = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'

def require(condition, message):
    if not condition:
        raise SystemExit(message)

frozen = ROOT / 'publications/oa-rigidity-v1'
for path in (ROOT / 'lean-toolchain', frozen / 'lean-toolchain'):
    require(path.read_text().strip() == TC, f'wrong Lean pin: {path}')
lock = json.loads((frozen / 'lake-manifest.json').read_text())
mathlib, = (p for p in lock['packages'] if p['name'] == 'mathlib')
require(mathlib['rev'] == PIN and mathlib['inputRev'] == PIN, 'frozen Mathlib pin')
for row in (frozen / 'SOURCE-SHA256SUMS.txt').read_text().splitlines():
    digest, name = row.split(maxsplit=1)
    require(hashlib.sha256((frozen / name).read_bytes()).hexdigest() == digest, f'frozen OA file changed: {name}')

oa = ROOT / 'supplements/oa-cut-rigidity'
current = oa / 'lean437/current'
old = list((oa/'source').glob('*.lean')) + list((oa/'supplemental').glob('*.lean'))
require(len(old)==21 and all((current / p.name).is_file() for p in old), 'missing mapped OA legacy modules')
for p in (frozen/'current').glob('*.lean'):
    active = (current / p.name).read_bytes()
    archived = p.read_bytes()
    if p.name == 'Solution.lean':
        require(active.endswith(archived), 'frozen Solution changed, review the active theorem mapping')
        require(all(line.startswith(b'import ') for line in active[:-len(archived)].splitlines()), 'not an import-only extension of frozen Solution')
    else:
        require(active == archived, f'active/frozen OA source differs: {p.name}')

archive = ROOT / 'OLS3-Verification.zip'
require(hashlib.sha256(archive.read_bytes()).hexdigest()=='759fa227013a9b4a1c95cb004a26821797e11f5aeb86ba18217b5f1e210e4d49', 'historical OLS3 ZIP changed')
with zipfile.ZipFile(archive) as z:
    sources = [n for n in z.namelist() if n.endswith('.lean')]
    require(len(sources)==5, 'OLS3 inventory changed')
    for n in sources:
        require(z.read(n)==(ROOT/'lean'/Path(n).name).read_bytes(), f'current OLS3 source differs: {n}')
upstream = ROOT / 'supplements/yeo-rank-drops/upstream/first-rank-drop-Supplement.zip'
require(hashlib.sha256(upstream.read_bytes()).hexdigest() == '09f4f03832a5a23815c35a592a20976318c2eab8b7230c37b9251b6d47bb20d0', 'Yeo original DOI ZIP changed')
subprocess.run([sys.executable, '-I', str(ROOT/'replay_paper_archive.py'), str(ROOT/'MATH-Lean-proofs.zip'), '--audit-only'], check=True)
print('Canonical Lean/Mathlib locks, frozen OA source hashes and all five OLS3 mappings checked.')
