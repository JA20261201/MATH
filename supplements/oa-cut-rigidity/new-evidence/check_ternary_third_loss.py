# OA9 matched third-loss obstruction: exact support verifier
# Python 3, standard library only. No bounded search over B, d, or signs.
from itertools import combinations, product
from collections import Counter

if not __debug__:
    raise SystemExit("Verification requires Python without -O/-OO; assertions are disabled.")

axes = tuple(range(4))
words = list(product(range(3), repeat=4))
code = [(s,t,(s+t)%3,(2*s+t)%3) for s,t in product(range(3), repeat=2)]
pairs = list(combinations(axes,2))
opp = {s:tuple(i for i in axes if i not in s) for s in pairs}
def proj(w,S): return tuple(w[i] for i in S)
def mix(w,c,S): return tuple(w[i] if i in S else c[i] for i in axes)
key = {S:{proj(c,S):c for c in code} for S in pairs}
cw = {S:{w:key[S][proj(w,S)] for w in words} for S in pairs}
def typ(R): return "".join(map(str,sorted(len({r[i] for r in R}) for i in axes)))
passed = Counter(); rejected = Counter()
for R in combinations(words,3):
    # The row/col projection index sets belong to the same nine codeword IDs.
    if any(len({cw[S][r] for r in R} | {cw[opp[S]][r] for r in R}) != 6
           for S in pairs if 0 in S): continue
    t = typ(R); passed[t] += 1
    nz = {mix(cw[opp[S]][r],cw[S][r],S) for S in pairs if 0 in S for r in R}
    # Forbidden pairs for the projected pair-side row space.
    F = {S:{proj(cw[opp[S]][r],S) for r in R} for S in pairs}
    certified = False
    for D in [axes] + list(combinations(axes,3)):
        PS = [S for S in pairs if set(S)<=set(D)]
        # Pad omitted mode with zero; no condition depends on its value.
        W = [w for w in words if all(w[i]==0 for i in axes if i not in D)]
        safe = [w for w in W if all(proj(w,S) not in F[S] for S in PS)]
        if len(safe) != 6: continue
        for z in safe:
            for w in W:
                zero=False; forced=set()
                for S in PS:
                    if proj(w,S) not in F[S]: continue
                    if all(z[i]==w[i] for i in D if i not in S):
                        forced.add(mix(w,cw[S][z],S))
                    else: zero=True
                if zero and (forced & nz):
                    certified=True; break
            if certified: break
        if certified: break
    if certified: rejected[t] += 1
assert passed == rejected == Counter({"1333":24,"2223":72,"2333":72})
print("support classes and direct modular contradictions:", dict(sorted(rejected.items())))
