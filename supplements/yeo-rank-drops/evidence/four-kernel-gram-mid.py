from runpy import run_path
from pathlib import Path
_lib=run_path(str(Path(__file__).with_name("four-kernel-gram.py")))
run,F,logs=_lib["run"],_lib["F"],_lib["logs"]
P=[(1,0),(1,-1),(2,-1),(3,-2),(5,-3)]
W=[579930,31700,30985,13106,1236]
S=run(P,W)
G=4*S+F(W[0],10**6)*logs(F(400))[0]
assert G>F(5605,100)
print('P>=400 implies w>=',int(G*10**9),'/1e9')
