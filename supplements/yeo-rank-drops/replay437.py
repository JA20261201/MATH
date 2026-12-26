#!/usr/bin/env python3
"""Replay the Yeo proof sources against the repository's canonical mathlib checkout.
Usage: python3 -I replay437.py /path/to/mathlib4 [--upstream source.zip] [--fetch-cache]
Uses the immutable, licensed upstream DOI archive mirrored alongside this script;
--upstream accepts another byte-identical copy.
Historical replay scripts/logs are not used, nor are any prebuilt project .oleans.
"""
import argparse, hashlib, importlib.util, io, json, os, re, subprocess, sys, tempfile, zipfile
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
TC = 'leanprover/lean4:v4.37.1'
DIGEST = '09f4f03832a5a23815c35a592a20976318c2eab8b7230c37b9251b6d47bb20d0'
LOCAL_BASE = set("""IncidentEnergy PrincipalDeletion RegularHarmonic RegularNonzero SchurGap SignConnectivity YeoInductionCore ActiveConnected ComponentAccounting IncidentSigns PathEnergy RegularCofactor RegularMinor YeoBoundaryInduction YeoInduction BoundaryMatrix RegularBlock UnsignedRegular YeoMatrixBridge RegularExponent YeoIncidentBridge YeoAssembly YeoFinal YeoRealClosure YeoMain""".split())
LOCAL_HP = set("""HighPrecisionStrict HighPrecisionScalar HighPrecisionConstants HighPrecisionFiniteFilter TorsionScalar TerminalScalar Q31Arithmetic TorsionKernel ProjectionRemoval TransposeTorsion StackedVolume BernoulliKL""".split())
IMPORT = re.compile(r'^(?:public )?import\s+([\w.]+)\s*(?:--.*)?$',re.M)

def fail(message):
    raise SystemExit(message)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mathlib',type=Path); p.add_argument('--upstream',type=Path); p.add_argument('--fetch-cache',action='store_true')
    p.add_argument('--inventory',action='store_true',help='list dependencies without claiming a build')
    p.add_argument('--source-dir',type=Path,default=HERE,help=argparse.SUPPRESS)
    args=p.parse_args(); here=args.source_dir.resolve(); ml=args.mathlib.resolve()
    sys.dont_write_bytecode=True
    spec=importlib.util.spec_from_file_location('proof_checks',here.parents[1]/'verify_lean.py')
    audit=importlib.util.module_from_spec(spec); spec.loader.exec_module(audit)
    archive=args.upstream or here/'upstream/first-rank-drop-Supplement.zip'
    parts=archive.read_bytes()
    if hashlib.sha256(parts).hexdigest()!=DIGEST: fail('upstream ZIP hash mismatch')
    with zipfile.ZipFile(io.BytesIO(parts)) as z:
        for line in z.read('SHA256SUMS').decode().splitlines():
            checksum,name=line.split(None,1)
            if hashlib.sha256(z.read(name)).hexdigest()!=checksum: fail('upstream manifest mismatch: '+name)
        refs={n[:-5].replace('/','.'):z.read(n).decode() for n in z.namelist()
              if re.fullmatch(r'ATG(?:/\w+)+\.lean',n)}
    def local(d):
        return {f.stem:f.read_text() for f in (here/d).glob('*.lean') if f.name!='KernelReplay.lean'}
    base=local('src'); hp=local('high-precision-lean')
    if set(base)!=LOCAL_BASE or set(hp)!=LOCAL_HP:
        fail('Yeo source inventory changed; classify the new or missing proof modules before replay')
    # Compatibility edits are exact replacements against the verified original
    # upstream bytes.  They are limited to proofs; keep original declarations.
    overlay=Path(__file__).with_name('yeo437-upstream-edits.json')
    if overlay.exists():
        for mod,fix in json.loads(overlay.read_text()).items():
            bucket=refs if mod in refs else base if mod in base else hp
            text=bucket[mod]
            if hashlib.sha256(text.encode()).hexdigest()!=fix['sha256']:fail('wrong upstream source: '+mod)
            for before,after in fix['edits']:
                if text.count(before)!=1:fail(f'{mod}: non-unique proof compatibility edit')
                text=text.replace(before,after)
            bucket[mod]=text
    own=base|hp|{'PrereqAudit':(here/'evidence/PrereqAudit.lean').read_text()}; src=refs|own
    cache=set(); graph=TopologicalSorter(); seen=set(); edges_by_module={}
    def visit(m):
        if m in seen:return
        seen.add(m); edges=[]
        for dep in IMPORT.findall(audit.clean(src[m])):
            if dep in src: edges.append(dep); visit(dep)
            elif dep=='Mathlib' or dep.startswith('Mathlib.'):cache.add(dep)
            elif dep not in ('Std','Lean'):fail('unresolved import: '+dep)
        edges_by_module[m]=set(edges); graph.add(m,*edges)
    for m in sorted(own):visit(m)
    order=list(graph.static_order())
    print(f'Inventory: {len(base)} base + {len(hp)} extension proof modules; 1 prerequisite audit; {len(seen-set(own))} DOI dependencies',flush=True)
    if args.inventory:
        print('\n'.join(sorted(cache)));return
    hash_=subprocess.check_output(['git','-C',ml,'rev-parse','HEAD'],text=True).strip()
    if (ml/'lean-toolchain').read_text().strip()!=TC or hash_!=PIN:fail('wrong toolchain or mathlib revision')
    # Pin the original exposed claims, not just an arbitrary count of reports.
    for mod,expected in {'YeoMain': {'main_real_lower','main_integer_lower','main_paths_exact','main_paths_exact_iff','main_one_bit_exact'}, 'BernoulliKL': {'kl_eq_ratio','kl_nonneg','kl_mono_right','kl_antitone_left'}}.items():
        if missing:=expected-set(audit.PRINT.findall(audit.clean(src[mod]))):fail(f'{mod}: missing public claim reports {sorted(missing)}')
    os.chdir(ml)
    v=subprocess.check_output(['lake','env','lean','--version'],text=True).strip()
    if not re.search(r'\bversion 4\.37\.1\b',v):fail('wrong actual Lean compiler: '+v)
    print(v,hash_,flush=True)
    if args.fetch_cache:subprocess.run(['lake','exe','cache','get',*sorted(cache)],check=True)
    with tempfile.TemporaryDirectory(prefix='yeo437-') as td:
        root=Path(td); env=dict(os.environ); env['LEAN_PATH']=str(root)+os.pathsep+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
        lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
        checker=subprocess.check_output(['lake','env','which','leanchecker'],text=True).strip()
        reports=0; failures=set(); skipped=set()
        for m in order:
            if edges_by_module[m] & (failures|skipped):
                skipped.add(m);continue
            file=root.joinpath(*m.split('.')).with_suffix('.lean');file.parent.mkdir(parents=True,exist_ok=True)
            file.write_text(src[m])
            if bad:=audit.FORBIDDEN.search(audit.clean(src[m])):fail(f"{m}: forbidden source token {bad[0]}")
            expected=audit.scan(file) if m in own else {}
            print('Compiling '+m,flush=True)
            res=subprocess.run([lean,'--json','--root='+str(root),'-DwarningAsError=true','-o',file.with_suffix('.olean'),file],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if res.returncode:
                print(f'FAIL {m}: '+res.stdout,flush=True);failures.add(m);continue
            if m in own:audit.audit(m,res.stdout,expected);reports+=len(expected)
            # leanchecker treats a dotted target as a prefix and may replay multiple
            # submodules at once. Serialize those tasks without skipping any kernel check.
            subprocess.run([checker,'-v',m],env={**env,'LEAN_NUM_THREADS':'1'},check=True)
        if failures or skipped:fail(f'Compilation failed: {sorted(failures)}; blocked dependents: {sorted(skipped)}')
        if reports < 111:fail(f'Yeo axiom-report coverage fell from 111 to {reports}')
        print(f'PASS: Yeo 4.37.1, {len(base)+len(hp)} proof modules + PrereqAudit; {len(seen-set(own))} upstream modules rebuilt and kernel checked; {reports} axiom reports')

if __name__=='__main__':main()
