"""Replay all historical ZIP sources read-only; run in pinned Mathlib after fetching --imports."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, subprocess, tempfile, zipfile
from graphlib import TopologicalSorter
P=pathlib.Path
p=argparse.ArgumentParser()
p.add_argument("archive",type=P); p.add_argument("--mathlib",type=P); p.add_argument("--imports",action="store_true"); p.add_argument("--audit-only",action="store_true"); p.add_argument("--jobs",type=int,default=2)
a=p.parse_args(); z=zipfile.ZipFile(a.archive)
def require(cond,msg):
    if not cond: raise SystemExit(msg)
# Historical published artifact: changes need an explicit versioned review.
require(hashlib.sha256(a.archive.read_bytes()).hexdigest()=="64964ee5ca4eaa3f04429b5521b9efd2acb9b76938d95973896bdf795c73ff28", "archive SHA256 mismatch")
members=[n for n in z.namelist() if n.endswith(".lean")]
require(len(members)==109 and len(set(members))==109, "source inventory changed; audit first")
H={k:h for h,k in (l.split(maxsplit=1) for l in z.read("SHA256SUMS").decode().splitlines())}
SRC={}
for n in members:
    require(re.fullmatch(r'(?:sources/[A-Za-z][A-Za-z0-9]*|verify_main_axioms)\.lean',n), n)
    b=z.read(n)
    if n.startswith("sources/"): require(hashlib.sha256(b).hexdigest()==H[n], f"bad hash: {n}")
    SRC[P(n).stem]=b.decode()
IMPORT=re.compile(r"(?m)^import[ \t]+(\w[.\w]*)[ \t]*(?:--[^\n]*)?$")
def imports(body):
    hits=IMPORT.findall(body)
    require(len(hits)==len(re.findall(r"(?m)^import\s",body)), "unexpected import syntax")
    return set(hits)
graph={m:imports(b)&SRC.keys() for m,b in SRC.items()}
mods=tuple(TopologicalSorter(graph).static_order())
external=set.union(*(imports(b) for b in SRC.values()))-SRC.keys()
require(all(k.split('.')[0] in {'Mathlib','Lean','Std','Init','Aesop','Qq'} for k in external),"unresolved import")
q=re.findall(r"(?m)^#print axioms (\S+)",SRC["verify_main_axioms"])
require(len(set(q))==len(q)==14,"flagship inventory changed")
if a.imports: print(*sorted(k for k in external if k.startswith('Mathlib')),sep='\n');quit()
if a.audit_only: print(f"PASS: {len(mods)} topologically ordered sources, {len(q)} flagship reports expected");quit()
A=a.mathlib.resolve()
PIN="58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf"
def get(args):return subprocess.check_output(args,cwd=A,text=True).strip()
require(get(['git','rev-parse','HEAD'])==PIN,'Mathlib pin mismatch')
require((A/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.1','toolchain pin mismatch')
require(re.search(r'\bversion 4\.37\.1(?:,|\s)',get(['lake','env','lean','--version'])),'Lean binary mismatch')
base=json.loads(get(['lake','env','python3','-c','import json,os;print(json.dumps(dict(os.environ)))']))
# Do not inherit project paths or rely on hidden artifacts from the original distribution.
with tempfile.TemporaryDirectory(prefix='math-zip-replay-') as tmp:
    w=P(tmp)
    env=dict(base); env['LEAN_PATH']=tmp+os.pathsep+base['LEAN_PATH']
    for m,b in SRC.items(): (w/(m+'.lean')).write_text(b)
    def run(m):
        print('build',m,flush=True)
        out=subprocess.run(['lean','--json',f'--root={w}','-o',str(w/(m+'.olean')),str(w/(m+'.lean'))],cwd=A,env=env,capture_output=True,text=True)
        if out.returncode: raise RuntimeError(m+': '+out.stdout+out.stderr)
        wanted=set(q) if m=='verify_main_axioms' else set()
        for line in out.stdout.splitlines():
            item=json.loads(line); data=item['data']
            require('sorryAx' not in data and not ("uses 'sorry'" in data),m+': '+data)
            if m=='verify_main_axioms':
                hit=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",data)
                if hit:
                    require(hit[1] in wanted and set(filter(None,(i.strip() for i in (hit[2] or '').split(',')))) <= {'propext','Classical.choice','Quot.sound'},data); wanted.remove(hit[1])
            if m=='ConicsCoefficient' and 'axioms' in data: print('finite-census trust:',data,flush=True)
        require(not wanted,f'missing reports: {wanted}')
        subprocess.run(['leanchecker','-v',m],env=env,cwd=A,check=True)
    ts=TopologicalSorter(graph); ts.prepare()
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futures={}
        while ts.is_active():
            for m in ts.get_ready(): futures[ex.submit(run,m)]=m
            done,_=concurrent.futures.wait(futures,return_when=concurrent.futures.FIRST_COMPLETED)
            for f in done: f.result();ts.done(futures.pop(f))
    print(f'PASS: {len(mods)} archive modules replayed; {len(q)} flagship reports restricted to standard axioms. Finite-census native_decide dependencies disclosed above.')
