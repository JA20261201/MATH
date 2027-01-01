#!/usr/bin/env python3
"""Finite exact replay of nonsplit ordinary branch calculations.
No dependencies or input files. This is not Lean or a sheaf proof checker.
Run python3 -I -B verify.py [--negative-fixture].
"""
from itertools import product
import sys


class Failure(Exception):
    pass


def require(ok, why):
    if not ok:
        raise Failure(why)


def weighted_cone(d, degrees):
    r = sum(degrees)
    total = sum(a * b for a, b in zip(d, degrees))
    if total % (r - 1):
        return False
    b = total // (r - 1)
    return all(b - x >= 0 for x in d)


def expanded(d, degrees):
    return tuple(x for x, f in zip(d, degrees) for _ in range(f))


def ordinary_cone_table(r, cap):
    # Independently enumerate nonnegative coefficient tuples for the split
    # co-singleton generators. Every coefficient is bounded by cap, since
    # each contributes to at least one coordinate of the resulting vector.
    table = set()
    for a in product(range(cap + 1), repeat=r):
        s = sum(a)
        v = tuple(s - x for x in a)
        if max(v) <= cap:
            table.add(v)
    return table


def orbit_checks():
    for ds in ((2,), (1, 2), (2, 2), (1, 1, 2), (3,), (1, 3), (2, 3)):
        r, cap = sum(ds), 4
        table = ordinary_cone_table(r, cap)
        good = 0
        for d in product(range(-1, cap + 1), repeat=len(ds)):
            a = weighted_cone(d, ds)
            b = expanded(d, ds) in table
            require(a == b, 'weighted/split cone discrepancy')
            if a:
                total = sum(f * v for f, v in zip(ds, d))
                c = [total // (r - 1) - v for v in d]
                require(tuple(sum(c[j] * (ds[j] - int(i == j))
                                  for j in range(len(ds))) for i in range(len(ds))) == d,
                        'orbit generator reconstruction')
                good += 1
        # The length-profile comparison uses arbitrary starting lengths,
        # not just a jump with initial zero. Check both USC orientations.
        vectors = list(product(range(3), repeat=len(ds)))
        pairs = 0
        for v, w in product(vectors, repeat=2):
            for source in (True, False):
                d = tuple((x-y) * (1 if source else -1) for x, y in zip(v,w))
                sigma_v = sum(x*f for x,f in zip(v,ds))
                sigma_w = sum(x*f for x,f in zip(w,ds))
                # scale eta to keep integer arithmetic; specialization
                # requires eta increase (fixed source) or decrease (target).
                ev = tuple((r-1)*x-sigma_v for x in v)
                ew = tuple((r-1)*x-sigma_w for x in w)
                criterion = ((sigma_v-sigma_w) % (r-1) == 0 and
                             all((b-a)*(1 if source else -1) >= 0 for a,b in zip(ev,ew)))
                require(criterion == (expanded(d, ds) in table),
                        'profile semicontinuity discrepancy')
                pairs += 1
        print(f'degrees={ds}: {good} cone vectors; {pairs} oriented profile comparisons')


# Exact F_25 = F_5[t]/(t^2-2). Encoded elements a+5*b.
p = 5


def add(x,y):
    return (x%p+y%p)%p + p*((x//p+y//p)%p)


def neg(x):
    return (-x%p)%p + p*((- (x//p))%p)


def mul(x,y):
    a,b=x%p,x//p; c,d=y%p,y//p
    return (a*c+2*b*d)%p + p*((a*d+b*c)%p)


def power(x,n):
    y=1
    for _ in range(n):
        y=mul(y,x)
    return y


def inv(x):
    require(x != 0, 'inverse zero')
    return power(x,23)


def conj(x):
    return power(x,5)


def rank(rows):
    if not rows:
        return 0
    a=[row[:] for row in rows]
    h=0
    for j in range(len(a[0])):
        q=next((i for i in range(h,len(a)) if a[i][j]),None)
        if q is None:
            continue
        a[h],a[q]=a[q],a[h]
        a[h]=[mul(v,inv(a[h][j])) for v in a[h]]
        for i in range(h+1,len(a)):
            c=a[i][j]
            if c:
                a[i]=[add(x,neg(mul(c,y))) for x,y in zip(a[i],a[h])]
        h+=1
        if h==len(a):
            break
    return h


def dot(x,y):
    s=0
    for a,b in zip(x,y):
        s=add(s,mul(a,b))
    return s


def mv(mat,vec):
    return [dot(row,vec) for row in mat]


def basisrow(n,j):
    return [int(i==j) for i in range(n)]


def field_checks():
    require(all(mul(x,inv(x))==1 for x in range(1,25)), 'field inversion')
    require(all(conj(conj(x))==x for x in range(25)), 'Frobenius order')
    require([x for x in range(25) if conj(x)==x]==list(range(5)), 'fixed field')
    require(all(conj(mul(x,y))==mul(conj(x),conj(y)) for x,y in product(range(25),repeat=2)),
            'Frobenius multiplicativity')


def flag_replay(degrees, profiles, L, corrupt=False):
    """Expanded geometric branches with conjugate Vandermonde columns.

    Work in the direct-sum graph basis D'_j and C0. The constant U is
    the graph d -> -F d in this basis. B_i keeps C0 and every coordinate
    except the flagged initial segments in other branches.
    """
    r=sum(degrees)
    require(r%5!=0, 'trace denominator zero')
    require(all((L-sum(f*x for f,x in zip(degrees,v)))%(r-1)==0 for v in profiles),
            'profile congruence')
    flags=[expanded(tuple(x+(L-sum(f*y for f,y in zip(degrees,v)))//(r-1)
                          for x in v),degrees) for v in profiles]
    require(all(min(k)>=0 for k in flags), 'negative flag size')
    caps=[max(k[j] for k in flags) for j in range(r)]
    orbit_starts=[]
    b=0
    for f in degrees:
        orbit_starts.append(b); b+=f
    indices=[]; ts=[]; branch_perm=list(range(r))
    available_fixed=iter(range(5))
    available_pairs=iter(x for x in range(25) if x<conj(x))
    m=0
    for start,f in zip(orbit_starts,degrees):
        require(f in (1,2), 'fixture field supports only degrees 1,2')
        cap=caps[start]
        require(all(caps[start+i]==cap for i in range(f)), 'non-equivariant flags')
        vals=[next(available_fixed if f==1 else available_pairs) for _ in range(cap)]
        for j in range(f):
            indices.append(list(range(m,m+cap))); m+=cap
            ts += vals if j==0 else [conj(t) for t in vals]
        if f==2:
            branch_perm[start],branch_perm[start+1]=start+1,start
    coordperm=list(range(m+L))
    for i in range(r):
        for a,b in zip(indices[i],indices[branch_perm[i]]):
            coordperm[a]=b
    if corrupt:
        # Duplicate a whole conjugate orbit of parameters. This preserves
        # Frobenius equivariance but violates independence of selected flags.
        q=next(i for i in range(r) if branch_perm[i]!=i and i<branch_perm[i])
        require(len(indices[q])>=2,'bad tamper fixture')
        ts[indices[q][1]]=ts[indices[q][0]]
        qq=branch_perm[q]
        ts[indices[qq][1]]=ts[indices[qq][0]]
    F=[[power(t,a) for t in ts] for a in range(L)]
    require(all(F[a][coordperm[j]]==conj(F[a][j]) for a in range(L) for j in range(m)),
            'Vandermonde Frobenius mismatch')
    U=[[int(a==b) for b in range(m)] for a in range(m)]+[[neg(x) for x in row] for row in F]
    n=m+L
    anchors=[]
    for i in range(r):
        A=[]
        for j in range(n):
            row=[0]*n
            if j in indices[i]: row[j]=1
            if j>=m: row[j]=inv(r%5)
            A.append(row)
        anchors.append(A)
    for a,b in product(range(n),repeat=2):
        s=0
        for A in anchors: s=add(s,A[a][b])
        require(s==int(a==b),'anchor sum not identity')
    for i in range(r):
        j=branch_perm[i]
        require(all(conj(anchors[i][a][b])==anchors[j][coordperm[a]][coordperm[b]]
                    for a,b in product(range(n),repeat=2)), 'anchor equivariance')
    checked=0
    for v,k in zip(profiles,flags):
        vv=expanded(v,degrees)
        matrices=[]
        for i in range(r):
            omit=set(a for j in range(r) if j!=i for a in indices[j][:k[j]])
            require(len(omit)==L-vv[i], 'weighted capacity')
            rows=[basisrow(n,a) for a in range(n) if a not in omit]
            matrices.append(rows+anchors[i])
            # B_i restricted to U is tested separately: appended anchors
            # cannot hide a deficient Vandermonde block.
            rank_u=rank([U[a] for a in range(n) if a not in omit])
            require(rank_u==m,'flag projection not injective on U')
            require(rank(rows+anchors[i])==rank(rows)==n-len(omit),'anchor changes kernel')
            require(rank(rows)-rank_u==vv[i],'length mismatch')
            require({coordperm[a] for a in omit}==
                    {a for j in range(r) if j!=branch_perm[i]
                     for a in indices[j][:k[j]]}, 'flag equivariance')
            checked+=1
        joint=[a for M in matrices for a in M]
        require(rank(joint)==n,'combined injectivity')
        pure=tuple(n-rank([a for j,M in enumerate(matrices) if j!=i for a in M])
                   for i in range(r))
        require(pure==k,'pure rank discrepancy')
        common=n-sum(pure)
        require(all(rank(M)==common+pure[i] for i,M in enumerate(matrices)),
                'diagonal-plus-pure rank discrepancy')
    print(f'conjugate flags degrees={degrees}: {checked} branch ranks, {len(profiles)} joint decompositions; trace anchor checked')


def target_generator_replay():
    # Each selected orbit contributes one moving diagonal constraint system
    # per geometric member. Simultaneously permute the geometric branches
    # and their conjugate summand; this is the orbit descent model.
    degrees=(1,2,2)
    r=sum(degrees)
    perm=[0,2,1,4,3]
    start=0
    checks=0
    for f in degrees:
        seeds=list(range(start,start+f))
        start+=f
        h=2
        w=f*h
        n=r*w
        coord=lambda b,j,a: b*w+seeds.index(j)*h+a
        for zero in (False,True):
            rows=[]
            by_key={}
            for j in seeds:
                scalar=0 if zero else (5 if j==seeds[0] and f==2 else
                                       conj(5) if f==2 else 1)
                for b in range(r):
                    if b==j: continue
                    row=basisrow(n,coord(b,j,0))
                    if not zero:
                        row[coord(j,j,0)]=neg(1)
                        row[coord(j,j,1)]=neg(scalar)
                    rows.append(row); by_key[j,b]=row
            for (j,b),row in by_key.items():
                other=by_key[perm[j],perm[b]]
                require(all(conj(row[coord(c,k,a)])==other[coord(perm[c],perm[k],a)]
                            for c in range(r) for k in seeds for a in range(h)),
                        'target orbit equations not equivariant')
            R=rank(rows)
            require(R==f*(r-1),'target quotient rank not constant')
            proj=[]; pure=[]
            for b in range(r):
                selector=[basisrow(n,b*w+a) for a in range(w)]
                proj.append(rank(rows+selector)-R)
                pure.append(w-rank([row[b*w:(b+1)*w] for row in rows]))
            loss=tuple(w-a for a in proj)
            expected=tuple(f-int(i in seeds) if zero else 0 for i in range(r))
            require(loss==expected,'target co-singleton orbit generator mismatch')
            c=proj[0]-pure[0]
            require(all(a-b==c for a,b in zip(proj,pure)) and
                    sum(proj)-(n-R)==(r-1)*c,'target diagonal plus pure mismatch')
            checks+=1
    print(f'target orbit generators: {checks} conjugate constraint systems, equal quotient ranks')


def minimum_d_check():
    # Independent bounded integer feasibility enumeration: enumerate k,
    # produce lambda through the defining branch equations, then compare
    # with the weighted formula for d on every sampled length vector.
    cases=0
    for ds in ((2,), (1,2), (2,2), (1,1,2), (1,3), (2,3)):
        r=sum(ds)
        for d in range(7):
            feasible=set()
            for k in product(range(d+1),repeat=len(ds)):
                total=sum(f*x for f,x in zip(ds,k))
                lam=tuple(d-total+x for x in k)
                if min(lam)>=0:
                    feasible.add(lam)
            for lam in product(range(5),repeat=len(ds)):
                sigma=sum(x*f for x,f in zip(lam,ds))
                minimum=sigma-(r-1)*min(lam)
                allowed=(d>=minimum and (d-sigma)%(r-1)==0)
                require(allowed==(lam in feasible), 'exact d minimum mismatch')
                cases+=1
    print(f'exact quotient d: {cases} integer feasibility comparisons')


def exact_target_d_fixture(degrees, profiles, d):
    # Construct the kernel directly inside (W^r) ⊕ C0, with C0
    # embedded diagonally on all branches. Rank of the quotient row
    # stays d because its C0 block is the identity.
    r=sum(degrees)
    sigmas=[sum(f*x for f,x in zip(degrees,v)) for v in profiles]
    require(all((d-sigma)%(r-1)==0 for sigma in sigmas),'exact d congruence')
    compressed=[tuple(x+(d-sigma)//(r-1) for x in v)
                for v,sigma in zip(profiles,sigmas)]
    require(all(min(k)>=0 for k in compressed),'negative exact d flag')
    # Fixtures are chains written general -> special, so LSC means
    # that ranks may only decrease.
    require(all(all(x>=y for x,y in zip(a,b))
                for a,b in zip(compressed,compressed[1:])), 'target flag not LSC')
    flags=[expanded(k,degrees) for k in compressed]
    h=max(max(k) for k in flags)
    perm=list(range(r))
    slots=[]
    avail_fixed=iter(range(5))
    avail_pairs=iter(x for x in range(25) if x<conj(x))
    start=0
    for f in degrees:
        require(f in (1,2),'only quadratic field fixtures')
        a=[next(avail_fixed if f==1 else avail_pairs) for _ in range(h)]
        slots.append(a)
        if f==2:
            slots.append([conj(t) for t in a])
            perm[start],perm[start+1]=start+1,start
        start+=f
    n=r*h+d
    for v,k in zip(profiles,flags):
        # Matrix of q on the unnormalized target residue space.
        # Columns outside each initial flag vanish at the chosen point.
        rows=[[power(slots[j][a],b) if a<k[j] else 0
               for j in range(r) for a in range(h)] +
              [int(a==b) for a in range(d)] for b in range(d)]
        R=rank(rows)
        require(R==d,'fixed-target quotient is not onto')
        require(all(conj(rows[b][j*h+a])==rows[b][perm[j]*h+a]
                    for b in range(d) for j in range(r) for a in range(h)),
                'fixed-target exact d equivariance')
        projections=[]; pure=[]
        for j in range(r):
            selector=[basisrow(n,j*h+a) for a in range(h)] + [
                basisrow(n,r*h+a) for a in range(d)]
            projections.append(rank(rows+selector)-R)
            # Pure means diagonal coordinate zero and every other
            # branch coordinate zero.
            pure.append(h-rank([row[j*h:(j+1)*h] for row in rows]))
        loss=tuple(h+d-x for x in projections)
        require(loss==expanded(v,degrees),'exact target d projection defect')
        require(tuple(pure)==tuple(h-x for x in k),'exact target pure ranks')
        require(all(a-b==sum(k) for a,b in zip(projections,pure)) and
                sum(projections)-(n-R)==(r-1)*sum(k),
                'exact target common diagonal rank mismatch')
    require(d==max(sigma-(r-1)*min(v) for v,sigma in zip(profiles,sigmas)),
            'fixture did not use exact minimum quotient')
    print(f'exact target quotient degrees={degrees}, d={d}: {len(profiles)} changing rank profiles')



def main():
    if sys.argv[1:]==['--negative-fixture']:
        flag_replay((1,2),[(2,1),(0,0)],4,corrupt=True)
        raise Failure('negative fixture passed unexpectedly')
    require(not sys.argv[1:],'usage: verify.py [--negative-fixture]')
    print('Nonsplit ordinary branches: finite exact replay')
    field_checks()
    orbit_checks()
    target_generator_replay()
    minimum_d_check()
    exact_target_d_fixture((1,2),[(0,0),(2,1)],2)
    exact_target_d_fixture((2,2),[(1,1),(2,3)],4)
    flag_replay((1,2),[(2,1),(0,0)],4)
    flag_replay((2,2),[(3,3),(1,2),(2,1),(0,0)],12)
    flag_replay((1,1,2),[(2,2,1),(0,0,0)],6)
    try:
        flag_replay((1,2),[(2,1),(0,0)],4,corrupt=True)
    except Failure as e:
        require(str(e)=='flag projection not injective on U', 'wrong negative failure: '+str(e))
    else:
        raise Failure('corruption missed')
    print('PASS: exact finite cone, Frobenius, weighted flags, exact quotient d and trace-anchor checks; not a proof checker')


if __name__=='__main__':
    try:
        main()
    except Failure as e:
        print('FAIL: '+str(e),file=sys.stderr)
        sys.exit(1)
