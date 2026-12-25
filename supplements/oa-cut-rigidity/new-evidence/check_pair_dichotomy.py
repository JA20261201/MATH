from itertools import product
from math import prod

# Actual full ternary OA, apply j disjoint pairs and verify every integer lift.
C=sorted((i,j,(i+j)%3,(i+2*j)%3) for i,j in product(range(3),repeat=2))
W=list(product(range(3),repeat=4)); n=len(C)
for a in (2,3,4,7,16,33,100):
 b=a+1;d=a*b;M=d*d
 for j in range(1,n//2+1):
  R={x:0 for x in W}; lifted={x:d*int(x in C) for x in W}
  for u,v in zip(C[:2*j:2],C[1:2*j:2]):
   dif=[i for i in range(4) if u[i]!=v[i]]; D=len(dif)
   l=pow(a, -2*(D-1), b*b); m=pow(b,-2*(D-1),a*a)
   factors=[]
   for i in range(4):
    f=[0]*3
    if i in dif:
     f[u[i]]=a*a*(l if i==dif[-1] else 1)
     f[v[i]]=b*b*(m if i==dif[-1] else 1)
    else:f[u[i]]=1
    factors.append(f)
   for x in W:
    sx=prod(factors[i][x[i]] for i in range(4))
    lifted[x]+=sx-d*(int(x==u)+int(x==v))
   R[u]-=a;R[v]+=b
  B={x:(lifted[x]-d*int(x in C)-R[x])//M for x in W}
  assert all(lifted[x]==d*int(x in C)+R[x]+M*B[x] for x in W)
  E=sum(r*r for r in R.values())
  assert E==j*(2*d+1)<j*d*d
 print(f"a={a}, d=Q={d}, verified j=1..{n//2}, one-pair energy={2*d+1}")
print("PASS: every scaled lift entry, explicit product factors, and all pair residual energies")
