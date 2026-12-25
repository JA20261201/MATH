"""Replay both finite cover stages, compare outputs byte-for-byte, then check all J."""
import pathlib, tempfile, subprocess, sys
base=pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as td:
    out=pathlib.Path(td)
    for stem,files in [('q32-ninth-final-seed',['bad63.json']),
                       ('q32-ninth-final-refine',['persistent-open63.json','persistent-profiles.json'])]:
        result=subprocess.check_output(['node',str(base/(stem+'.js')),str(base),str(out)])
        assert result==(base/(stem+'.log')).read_bytes(),stem
        for f in files:assert (out/f).read_bytes()==(base/f).read_bytes(),f
        print(result.decode().strip())
    result=subprocess.check_output([sys.executable,str(base/'f9-mixed-profile.py'),str(out/'persistent-profiles.json')])
    assert result==(base/'f9-mixed-profile.log').read_bytes()
    print(result.decode().strip())
print('PASS full seed/refinement output bytes and exact polynomial constraints')
