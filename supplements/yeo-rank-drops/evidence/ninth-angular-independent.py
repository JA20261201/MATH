"""Independent continuous-budget check, including potential odd-degree exclusion. Usage: python verify-angular.py ARCHIVE_DIR"""
from fractions import Fraction as F
import json, pathlib, sys
p=pathlib.Path(sys.argv[1])
D=lambda x:F(str(x))
ln2=D('.693147')
facets=[('13.23645','.4591','1.16','1.818'),('13.144298219','.579930','1.416','1.805'),('12.95215','.680','1.620','1.78824')]
for c,ff,d,ac in [('.562','13.14596943','.190','.894164'),('.595','13.06320252','.175','.892780'),('.582','13.10030872','.201','.892160'),('.721','12.89762433','.029','.898393')]:
 facets.append((D(ff),D(c),D('1.16')+4*D(d),2*D(ac)))
facets=[tuple(map(D,f)) for f in facets]
direct=[tuple(map(D,z)) for z in [(13.23645,.4591,1.08,.928),(13.144298219,.579930,1.208,.92095),(12.95215,.680,1.310,.91256),(13.14596943,.562,1.460,.912602),(13.06320252,.595,1.538,.907842),(13.10030872,.582,1.484,.910535),(12.89762433,.721,1.138,.916831)]]
mixed=0
for r,s,j,v,a,L,need,cap,amax,e,f,t,u in json.loads((p/'persistent-profiles.json').read_text()):
 m=r-j
 if not m:continue
 mixed+=1;w=63+75-r; energy=F(63*e,10**9)
 upper=min(D('2.074')*m+2*(w-5*ff-c*2*L*ln2)-al*ln2*a-ec*energy for ff,c,al,ec in facets)
 alphacap=min((w-5*ff-2*c*L*ln2-ec*energy)/(al*ln2) for ff,c,al,ec in direct)
 assert int(alphacap)==amax==a==2
 assert int(upper)==cap and upper>=need and upper-D('2.074')<need
print('PASS',mixed,'mixed witness envelopes independently recomputed; every one fails after removing one even-factor degree')
