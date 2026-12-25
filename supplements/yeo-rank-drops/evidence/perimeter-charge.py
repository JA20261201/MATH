#!/usr/bin/env python3
"""Exact perimeter check after the established connected-mask/primitive-island filters."""
from fractions import Fraction
from collections import Counter
from pathlib import Path
import runpy
m=runpy.run_path(str(Path(__file__).with_name('primitive-islands.py')))
host,bits,comp,peel,masks=(m[k] for k in ('host','bits','comp','peel','bitmasks'))
for kind,k,extremal,second in [('T',3,0,Fraction(1,2)),('T',4,0,Fraction(3,4)),('S',14,14,Fraction(5,6)),('S',16,16,Fraction(5,6))]:
 H=host(kind,k);n=len(H);f=(1<<n)-1;adj=masks(H);ct=Counter()
 for M in range(1,f):
  if comp(M,adj)!=M:continue
  miss=f^M;rows=[adj[i]&miss for i in bits(M)];mark=peel(rows);rem=miss
  while rem:
   c=comp(rem,adj)
   if c&~mark==0:break
   rem^=c
  if rem:continue
  B=sum(x.bit_count() for x in rows)
  ratio=Fraction(M.bit_count(),B)
  if ratio==Fraction(11,12):assert (M.bit_count(),B)==(11,12)
  ct[ratio]+=1
 assert ct[Fraction(11,12)]==extremal
 assert max(x for x in ct if x!=Fraction(11,12))==second
 print(f'{kind}{n}: surviving {sum(ct.values())}, exceptional {extremal}, nonexceptional max ratio {second}, masks attaining max {ct[second]}')
