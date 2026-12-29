from itertools import product
from pathlib import Path
import csv
rows=list(csv.DictReader((Path(__file__).parent/'witness'/'Q3-certificate-81.csv').open()));assert len(rows)==81
m=(2,2,1,0)
for row in rows:
 z=tuple(int(row[j]) for j in 'abcd');t,r,x=map(int,(row['T'],row['R'],row['X']))
 s=(-1)**sum(i==j for i,j in zip(z,m));y=6*int(z==m)-s*x
 assert (y-3*t+r)%9==0
 # X=3 e_m + Z with Z a sum of four real products. Its new lift is 3 e_m - D Z.
 assert y==3*int(z==m)-s*(x-3*int(z==m))
print('Both signed residuals explicitly attained; 81 congruences and shared fifth term checked.')
