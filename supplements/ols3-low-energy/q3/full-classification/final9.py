"""Independent last-stage proof: only genuine 5- and 6-determinants, no Smith bases."""
from pathlib import Path
from itertools import combinations,product
from math import prod
grid=list(product(range(3),repeat=4)); pairs=((0,1),(0,2),(0,3))
words=[(a,b,(a+b)%3,(a+2*b)%3) for a,b in product(range(3),repeat=2)]
def rank3(M):
 a=[[x%3 for x in v] for v in M];r=0
 for j in range(len(a[0])):
  i=next((s for s in range(r,len(a)) if a[s][j]),None)
  if i is None:continue
  a[i],a[r]=a[r],a[i]
  for i in range(r+1,len(a)):
   if a[i][j]:
    f=a[i][j]*a[r][j];a[i]=[(v-f*w)%3 for v,w in zip(a[i],a[r])]
  r+=1
 return r
def det(A):
 a=[v[:] for v in A];d=1;sg=1;n=len(a)
 for k in range(n-1):
  i=next((i for i in range(k,n) if a[i][k]),None)
  if i is None:return 0
  if i!=k:a[i],a[k]=a[k],a[i];sg=-sg
  p=a[k][k]
  for i in range(k+1,n):
   v=a[i][k]
   for j in range(k+1,n):
    t=p*a[i][j]-v*a[k][j];assert t%d==0;a[i][j]=t//d
  d=p
 return sg*a[-1][-1]
def cut(x,P):
 C=sorted(set(range(4))-set(P));ind=[[0]*9 for _ in range(9)]; y=[]
 for i,a in enumerate(words):
  for j,b in enumerate(words):
   u=[0]*4
   for t in P:u[t]=a[t]
   for t in C:u[t]=b[t]
   ind[i][j]=grid.index(tuple(u))
  y.append([x.get(u,0)+3*int(i==j) for j,u in enumerate(ind[i])])
 return y,ind
subs=list(combinations(range(9),5))
def charts(R):
 equations=[]; prof=[]
 for P in pairs:
  M,ind=cut(R,P); r=rank3(M); pow3=3**(5-r)
  def test():
   for I in subs:
    for J in subs:
     h=det([[M[i][j] for j in J] for i in I]);assert h%pow3==0
     if h//pow3%3:return I,J
  result=test()
  if result is None:continue
  I,J=result;prof.append((r,I,J))
  for i in range(9):
   if i in I:continue
   for j in range(9):
    if j in J:continue
    rr=I+(i,);cc=J+(j,); B=[[M[i][j] for j in cc] for i in rr];h=det(B)
    assert h%(9*pow3)==0
    eq=[0]*82;eq[-1]=(-h//(9*pow3))%3
    for p in range(6):
     for q in range(6):
      V=[[v for t,v in enumerate(row) if t!=q] for s,row in enumerate(B) if s!=p]
      a=(-1)**(p+q)*det(V);assert a%pow3==0;eq[ind[rr[p]][cc[q]]]=a//pow3%3
    equations.append(eq)
 return equations,prof
def load(k):
 rows=[]
 for line in Path(k).read_text().splitlines():
  v=list(map(int,line.split()))[1:];rows.append(dict(zip(v[::2],v[1::2])))
 return rows

def dependence(E):
    # Return, in addition to independent rank testing, an explicit F3 linear
    # combination that cancels all 81 variables and leaves constant 1.
    piv={}
    for k,row in enumerate(E):
        w=row[:];h=[0]*len(E);h[k]=1
        for j in range(81):
            if not w[j]:continue
            if j not in piv:
                c=w[j];w=[q*c%3 for q in w];h=[q*c%3 for q in h];piv[j]=(w,h);break
            v,y=piv[j];c=w[j]
            w=[(s-c*t)%3 for s,t in zip(w,v)];h=[(s-c*t)%3 for s,t in zip(h,y)]
        else:
            if w[-1]:
                c=w[-1];h=[q*c%3 for q in h]
                assert [sum(v*r[j] for v,r in zip(h,E))%3 for j in range(82)]==[0]*81+[1]
                return [(k,v) for k,v in enumerate(h) if v]
    return None

def orbit(R, monomial=False):
    # Determine every physical 81-cell permutation by interpolation of the
    # four affine forms on the nine words; no stored permutation tables.
    ans=set()
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3==0:continue
        if monomial and not ((a==d==0) or (b==c==0)):continue
        for e,f in product(range(3),repeat=2):
            img=[words[3*((a*x+b*y+e)%3)+((c*x+d*y+f)%3)] for x,y,*_ in words]
            rules=[]
            for h in range(4):
                choices=[(i,s,img[0][h]) for i in range(4) for s in (1,2)
                         if all((s*w[i]+img[0][h])%3==z[h] for w,z in zip(words,img))]
                assert len(choices)==1;rules+=choices
            ty=tuple(sorted((grid.index(tuple((s*grid[k][i]+b)%3 for i,s,b in rules)),v) for k,v in R.items()))
            ans.add(ty)
    return ans
def run():
    cases=load('left9')
    assert cases
    certificates=[]; good=[]
    for k,R in enumerate(cases,1):
        equations,piv=charts(R)
        r=rank3([v[:-1] for v in equations]);s=rank3(equations)
        cert=dependence(equations)
        assert (r==s)==(cert is None)
        if r==s:good.append(R)
        else:certificates.append({'case':k,'residue':R,'pivots':piv,'combination':cert})
    root={1:1,2:1,10:1,11:-1,17:-1,28:-1,29:-1,34:-1,37:1}
    U=orbit(root);V=orbit({k:-v for k,v in root.items()})
    assert len(U)==len(V)==432 and U.isdisjoint(V)
    assert all(tuple(sorted(v.items())) in U|V for v in good)
    assert len(good)==12
    actual=set()
    for v in good:
        piece=orbit(v,monomial=True);assert len(piece)==72 and actual.isdisjoint(piece)
        actual |= piece
    assert actual==U|V
    def lines(arr):
        return b"".join((" ".join(f"{i}:{v}" for i,v in row)+"\n").encode() for row in sorted(arr))
    assert lines(actual)==lines(U|V)
    Path('signed864.txt').write_bytes(lines(actual))
    import json
    P=Path('contradictions9.json');P.write_text(json.dumps(certificates,separators=(',',':'))+'\n')
    Path('accepted9.json').write_text(json.dumps(good,separators=(',',':'))+'\n')
    print(f'{len(cases)} final signed H72 representatives: {len(certificates)} impossible by explicit 0 = 1; {len(good)} in the two attained AGL orbits.')
    print('Complete affine signed optimal residual union:',len(U|V))
if __name__=='__main__':run()
