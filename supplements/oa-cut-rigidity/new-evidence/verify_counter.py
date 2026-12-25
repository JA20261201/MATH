import itertools,json,pathlib
for p in sorted(pathlib.Path(__file__).parent.glob('counter-k*.json')):
 d=json.loads(p.read_text())
 k=d['k']; C=[tuple(a) for a in d['code']]; w=d['residual']; paths=d['paths']; n=2*k
 cuts={I for I in itertools.combinations(range(n),k) if 0 in I}
 assert len(C)==len(set(C)) and min(sum(a!=b for a,b in zip(x,y)) for x,y in itertools.combinations(C,2))>=k+1
 assert len(paths)==len(cuts) and {tuple(I) for x,y,z,I in paths}==cuts
 for x,y,z,I in paths:
  J=[j for j in range(n) if j not in I]
  def endpoint(v,I):
   S=[a for a in C if all(a[i]==w[v][i] for i in I)]
   assert len(S)==1
   return S[0]
  edges=[(endpoint(v,I),endpoint(v,J)) for v in (x,y,z)]
  assert edges[0][1]==edges[1][0] and edges[1][1]==edges[2][0]
  assert len({a for a,b in edges}|{b for a,b in edges})==4
 print(f'{p.name}: {len(C)} codewords, {len(cuts)} cuts, all directed 3-paths verified')
