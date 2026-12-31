#!/usr/bin/env python3
"""Independent exhaustive proof of the shared-lift census. Python 3.10+.
No calls to the JS checker. Optional --compare checks actual support sets
against previously exported results from node ... --supports.
"""
from itertools import permutations,product
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse

I=range(9)
words=list(product(range(3), repeat=4))
index={w:i for i,w in enumerate(words)}
code=[(i,j,(i+j)%3,(2*i+j)%3) for i,j in product(range(3),repeat=2)]
# Pair each mode with 0. Build the inverse table by splicing two actual
# codewords. This never calls an endpoint lookup on the 81 arbitrary cells.
def splice(k,i,j):
    return index[tuple(code[i if r in (0,k) else j][r] for r in range(4))]
joins=[{(i,j):splice(k,i,j) for i,j in product(I,repeat=2)} for k in (1,2,3)]
arcs=[{cell:ij for ij,cell in h.items()} for h in joins]
assert all(set(E)==set(range(81)) for E in arcs)
tracks=[[(1<<E[k][0],1<<E[k][1]) for k in range(81)] for E in arcs]
def shape(pos,supp):
    r=c=0
    for u in supp:
        a,b=pos[u]
        r|=a
        c|=b
    mid=r&c
    return (r|c)==511 and r.bit_count()==6 and c.bit_count()==6 and \
        all(not (mid&pos[x][0] and mid&pos[x][1]) for x in supp)

def path_test(k,supp):
    pairs={arcs[k][x] for x in supp}
    rows={i for i,j in pairs}
    cols={j for i,j in pairs}
    M=tuple(sorted(rows&cols))
    S=rows-cols
    U=cols-rows
    a=[s for s in permutations(S) if set(zip(s,M))<=pairs]
    c=[u for u in permutations(U) if set(zip(M,u))<=pairs]
    if not a or not c: return None
    # At most four edges in either block. Two matchings would use >=5.
    assert len(a)==len(c)==1
    s,u=a[0],c[0]
    extra=pairs-set(zip(s,M))-set(zip(M,u))
    nz=set(zip(u,s))
    for x,y in extra:
        if y in M: nz.add((u[s.index(x)],s[M.index(y)]))
        elif x in M: nz.add((u[M.index(x)],s[u.index(y)]))
        else: assert x in S and y in U
    return {joins[k][pair]:pair in nz for pair in product(U,S)}

def affine_permutations():
    # Every invertible linear map of F3^2 acts on the 4 projective forms.
    forms=[(1,0),(0,1),(1,1),(2,1)]
    for a,b,c,d in product(range(3),repeat=4):
        if (a*d-b*c)%3==0: continue
        for p,q in product(range(3),repeat=2):
            trans=[]
            for x,y in forms:
                v=((x*a+y*c)%3,(x*b+y*d)%3)
                (j,z),=[(j,z) for j,(f,g) in enumerate(forms) for z in (1,2)
                        if (z*f%3,z*g%3)==v]
                trans.append((j,z,(x*p+y*q)%3))
            out=tuple(index[tuple((z*w[j]+l)%3 for j,z,l in trans)] for w in words)
            assert len(set(out))==81
            assert {words[out[index[w]]] for w in code}==set(code)
            yield out

group=list(affine_permutations())
assert len(set(group))==432
def orbit(s):
    return {tuple(sorted(p[x] for x in s)) for p in group}
def orbits(A):
    A=set(A)
    ob=[]
    while A:
        rep=min(A)
        turn=orbit(rep)
        assert turn<=A
        A-=turn
        ob.append((rep,len(turn)))
    return ob

def census():
    generated=[0,0]
    first=[0,0]
    second=[0,0]
    third=[0,0]
    allcuts=[set(),set()]
    H=joins[0]
    for a,b,c,d,e,f,g,h,i in permutations(I):
        if not a<d<g: continue
        base=(H[a,b],H[b,c],H[d,e],H[e,f],H[g,h],H[h,i])
        S=(a,d,g)
        M=(b,e,h)
        U=(c,f,i)
        for z in range(-1,81):
            if z in base: continue
            extra=int(z!=-1)
            generated[extra]+=1
            if extra:
                r,t=arcs[0][z]
                # Shape 1 holds exactly for an extra S->M, S->U or M->U.
                if not ((r in S and (t in M or t in U)) or (r in M and t in U)):
                    continue
                supp=base+(z,)
            else: supp=base
            first[extra]+=1
            if not shape(tracks[1],supp): continue
            second[extra]+=1
            if not shape(tracks[2],supp): continue
            third[extra]+=1
            assert shape(tracks[0],supp)
            allcuts[extra].add(tuple(sorted(supp)))
    ret=[]
    for e in (0,1):
        compatible=set()
        allmatched=0
        bad=Counter()
        for s in allcuts[e]:
            tests=[path_test(k,s) for k in (0,1,2)]
            if None in tests: continue
            allmatched+=1
            yes={x for t in tests for x in t if t[x]}
            no={x for t in tests for x in t if not t[x]}
            bad[len(yes & no)]+=1
            if not yes&no: compatible.add(s)
        rep=tuple(sorted({7,11,21,27,40,53}|({34} if e else set())))
        assert orbit(rep)==compatible
        data=tuple(arr[e] for arr in [generated,first,second,third])+(
            len(allcuts[e]),allmatched,len(compatible))
        assert data==[(60480,60480,408,96,96,96,24),
                     (4536000,1270080,8784,288,288,288,72)][e]
        print(e+6,"generated/shape 1/2/3/distinct/matched/compatible",data)
        print("collision count histogram",sorted(bad.items()))
        print("all shapes by orbit",orbits(allcuts[e]))
        print("compatible orbit",orbits(compatible))
        ret.append((allcuts[e],compatible))
    return ret

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--compare")
    parser.add_argument("--out")
    args=parser.parse_args()
    found=census()
    expected=found[0][1]|found[1][1]
    if args.compare:
        from_ref={tuple(map(int,line.split(','))) for line in Path(args.compare).read_text().splitlines()
                  if line[:1].isdigit() and line.count(',')>=5}
        assert expected==from_ref
        print("Exact equality to the JS output",len(expected))
    for n,(alls,ok) in enumerate(found,start=6):
        for label,S in [("matched",alls),("compatible",ok)]:
            contents=''.join(','.join(map(str,s))+'\n' for s in sorted(S))
            print(n,label,len(S),sha256(contents.encode()).hexdigest())
            if args.out: (Path(args.out)/(label+str(n)+".csv")).write_text(contents)

if __name__=="__main__":
    main()
