import os, sys, json, subprocess, tempfile, shutil, pathlib, concurrent.futures
root=pathlib.Path(__file__).resolve().parent
project=pathlib.Path(sys.argv[1]).resolve()
head=subprocess.check_output(['git','-C',str(project/'.lake/packages/mathlib'),'rev-parse','HEAD'],text=True).strip()
assert head=='d13f23b723b8a846827a245b89c10fc7d3f11612'
print(subprocess.check_output(['lean','--version'],text=True).strip(),flush=True);print('Mathlib:',head,flush=True)
env=os.environ.copy()
with tempfile.TemporaryDirectory() as tmp:
    p=pathlib.Path(tmp)
    for s in (root/'src').glob('*.lean'):shutil.copyfile(s,p/s.name)
    env['LEAN_PATH']=tmp+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=project,text=True).strip()
    def run(m):
        r=subprocess.run(['lean','-DwarningAsError=true','--root='+tmp,'-o',str(p/(m+'.olean')),str(p/(m+'.lean'))],cwd=project,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        return m,r.returncode,r.stdout
    for level in json.loads((root/'levels.json').read_text()):
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as executor:
            for m,rc,out in executor.map(run,level):
                print('=== '+m+' ===',flush=True);print(out,end='',flush=True)
                if rc: raise SystemExit(rc)
print('ALL_LISTED_NEW_MODULES_COMPILED',flush=True)
