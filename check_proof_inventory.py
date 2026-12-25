"""Check that README build counts reflect the current verification manifest.
This checks inventory only, not the semantic scope of any proof.
"""
import ast
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
parsed = ast.parse((ROOT / 'verify_lean.py').read_text(encoding='utf-8'))
reports = next(ast.literal_eval(node.value) for node in parsed.body
               if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'MIN_REPORTS' for t in node.targets))
count = len(reports)
minimum = sum(reports.values())
graph = sum(name.startswith('CH') for name in reports)
other = count - graph
patterns = {
    'README.md': (r'currently configures (\d+) modules and a minimum of (\d+) named axiom reports \((\d+) graph modules; (\d+) other modules',
                  f'currently configures {count} modules and a minimum of {minimum} named axiom reports ({graph} graph modules; {other} other modules'),
    'README.zh-CN.md': (r'当前配置 (\d+) 个模块、至少 (\d+) 个具名公理报告（图论 (\d+) 个，其余 (\d+) 个',
                       f'当前配置 {count} 个模块、至少 {minimum} 个具名公理报告（图论 {graph} 个，其余 {other} 个'),
}
for name, (pattern, replacement) in patterns.items():
    path = ROOT / name
    source = path.read_text(encoding='utf-8')
    result = list(re.finditer(pattern, source))
    if len(result) != 1:
        raise SystemExit(f'{name}: expected exactly one inventory entry')
    if '--update' in sys.argv[1:]:
        path.write_text(re.sub(pattern, replacement, source), encoding='utf-8')
    elif tuple(map(int, result[0].groups())) != (count, minimum, graph, other):
        raise SystemExit(f'{name}: stale proof inventory; run python check_proof_inventory.py --update and review')
print(f'Inventory matches: {count} configured modules; minimum {minimum} axiom reports. This is not proof coverage.')
