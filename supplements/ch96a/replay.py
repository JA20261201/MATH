"""Replay only CH96a Solution's import closure and the MATH finite bridge."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from verify_lean import audit, scan, verify_toolchain

LOCAL = {"CHBase", "CHPower", "CHFiniteTransfer", "Finite"}
GOALS = {"CH.bound96a", "CH.triangle_shifted", "CH.triangle_finite", "CH.triangle_65", "CH.triangle_48"}
parser = argparse.ArgumentParser()
parser.add_argument("src", type=Path)
g = parser.add_mutually_exclusive_group(required=True)
g.add_argument("--imports", action="store_true")
g.add_argument("--build", type=Path)
args = parser.parse_args()
src = args.src.resolve()
mods = {p.relative_to(src).as_posix()[:-5].replace("/", "."): p for p in src.rglob("*.lean")}
dep_re = re.compile(r"^\s*(?:(?:private|public|meta) )*import ([\w.]+)", re.M)
graph, imported, todo = {}, set(), ["Finite"]
while todo:
    n = todo.pop()
    if n not in graph:
        ds = set(dep_re.findall(mods[n].read_text()))
        imported.update(d for d in ds if d == "Mathlib" or d.startswith("Mathlib."))
        graph[n] = ds & mods.keys()
        todo.extend(graph[n])
if not LOCAL | {"Solution", "CH96a.Main", "CH96a.Defs"} <= graph.keys():
    raise SystemExit("Missing proof entry point")
if args.imports:
    print("\n".join(sorted(imported)))
    sys.exit(0)
verify_toolchain()
out = args.build.resolve()
out.mkdir(exist_ok=False)
lean_env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(out), os.environ["LEAN_PATH"]]))

def compile_module(n):
    p = mods[n]
    dst = out / (n.replace(".", "/") + ".olean")
    dst.parent.mkdir(parents=True, exist_ok=True)
    flags = (["-DwarningAsError=true"] if n in LOCAL else
             ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"])
    result = subprocess.run(["lean", "--json", f"--root={src}", *flags, "-o", str(dst), str(p)],
                            env=lean_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(f"{n}: {result.stdout}")
    reports = 0
    if n in LOCAL:
        expected = scan(p)
        if n == "Finite" and not GOALS <= set(expected.values()):
            raise RuntimeError("Finite: missing bridge axiom reports")
        audit(n, result.stdout, expected)
        reports = len(expected)
        subprocess.run(["leanchecker", "-v", n], env=lean_env, check=True)
    print(f"PASS {n}", flush=True)
    return reports

ts = TopologicalSorter(graph)
ts.prepare()
reports = 0
with ThreadPoolExecutor(max_workers=2) as pool:
    running = {}
    while ts.is_active():
        for n in ts.get_ready():
            running[pool.submit(compile_module, n)] = n
        done, _ = wait(running, return_when=FIRST_COMPLETED)
        try:
            for fut in done:
                n = running.pop(fut)
                reports += fut.result()
                ts.done(n)
        except BaseException:
            for fut in running:
                fut.cancel()
            raise
print(f"PASS: {len(graph) - len(LOCAL)} external modules, {len(LOCAL)} local modules, {reports} local axiom checks.")
