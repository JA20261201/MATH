#!/usr/bin/env python3
"""Finite F2 replay of the alternating-block boundary construction.

Checks word functionals and every one-symbol jet at a=3 and a=5.
At a=3, computes the exact sparse residual coefficients on the full
tensor-product basis, slice by slice through all choices of scalar slots.
No huge tensor array or factor expansion is stored. Correction factors
are verified by their position/dual-basis support, not by evaluating all
4^12 original input tuples. This is a finite check, not a general proof.
"""
import argparse
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise ValueError(message)


def dot(u,v):
    return (u&v).bit_count() % 2


def rank(rows):
    pivots = {}
    for u in rows:
        while u:
            i = u.bit_length()-1
            if i in pivots:
                u ^= pivots[i]
            else:
                pivots[i] = u
                break
    return len(pivots)


def linear_forms():
    forms = {}
    for l in range(4):
        v = 1 << (l%2)
        other = 1 << (1-l%2)
        # Adjacent blocks first, then nonadjacent; all three basis forms
        # take value 1 at v. The first two also kill the opposite letter.
        hs = sorted((h for h in range(4) if h != l),
                    key=lambda h: (abs(h-l)!=1, h))
        for h,u in zip(hs,(v,v|4,v|other)):
            forms[l,h] = u
        check(rank(forms[l,h] for h in hs) == 3,"dependent forms")
        check(all(dot(forms[l,h],v)==1 for h in hs),"bad base evaluation")
        check(all(dot(forms[l,h],other)==0 for h in hs if abs(l-h)==1),
              "adjacent form failed to kill opposite letter")
        # Verify the map from a letter to the three label evaluations
        # is invertible, not merely full rank of the printed rows.
        vals = {tuple(dot(forms[l,h],u) for h in hs) for u in range(8)}
        check(len(vals)==8,"singular radical coordinate map")
    return forms


def word_data(a,forms):
    k = 4*a
    blocks = tuple(j//a for j in range(k))
    I = tuple(frozenset(range(g*a,(g+1)*a)) for g in range(4))
    complement = tuple(tuple(j for j in range(k) if j not in I[g]) for g in range(4))
    W = tuple(tuple(blocks[j]%2 for j in js) for js in complement)
    # Sparse coefficient table of each word functional. A replacement
    # with the base letter agrees with the canonical coefficient.
    L = []
    for h in range(4):
        coeff = {W[h]:1}
        for i,j in enumerate(complement[h]):
            l = blocks[j]
            for v in range(3):
                z = W[h][:i]+(v,)+W[h][i+1:]
                value = dot(forms[l,h],1<<v)
                check(z not in coeff or coeff[z]==value,"conflicting jet on same word")
                coeff[z] = value
        L.append({w for w,x in coeff.items() if x})
    return blocks,I,complement,W,L


def evaluate(L,h,w):
    return int(w in L[h])


def word_checks(a,forms):
    blocks,I,comp,W,L = word_data(a,forms)
    jets = 0
    for g in range(4):
        for h in range(4):
            check(evaluate(L,h,W[g])==int(g==h),"canonical word mismatch")
            for i,j in enumerate(comp[g]):
                for v in range(3):
                    w = W[g][:i]+(v,)+W[g][i+1:]
                    expected = dot(forms[blocks[j],h],1<<v) if g==h else 0
                    check(evaluate(L,h,w)==expected,"canonical one-letter jet mismatch")
                    jets += 1
            # By linearity also check arbitrary F2 tangent vector.
            for i,j in enumerate(comp[g]):
                for vec in range(8):
                    actual = 0
                    for v in range(3):
                        if vec>>v & 1:
                            actual ^= evaluate(L,h,W[g][:i]+(v,)+W[g][i+1:])
                    expected = dot(forms[blocks[j],h],vec) if g==h else 0
                    check(actual==expected,"arbitrary-vector jet mismatch")
                    jets += 1
    count = canonical = near = far = 0
    for js in combinations(range(4*a),a):
        J = frozenset(js)
        w = tuple(blocks[j]%2 for j in range(4*a) if j not in J)
        hits = tuple(len(J&group) for group in I)
        count += 1
        if max(hits)==a:
            canonical += 1
            check(w==W[hits.index(a)],"canonical deletion mismatch")
        elif max(hits)==a-1:
            near += 1
            check(all(evaluate(L,h,w)==0 for h in range(4)),"near word did not vanish")
        else:
            far += 1
    return count,canonical,near,far,jets


def residual_checks(a,forms):
    blocks,I,comp,W,L = word_data(a,forms)
    k = 4*a
    # Local ordered basis: owner input e_l plus three radical vectors
    # mapping to the three basis letters. v_l (parity letter) maps from
    # the sum of all other e_h by the chosen dual forms. All bases have
    # the same owner scalar dual x_l, with radical duals vanishing on e_l.
    local_basis = []
    local_dual = []
    for l in range(4):
        hlist = tuple(h for h in range(4) if h != l)
        cols = tuple(sum(dot(forms[l,h],1<<v)<<h for h in hlist) for v in range(3))
        check(rank((1<<l,)+cols)==4,"local input basis not invertible")
        check(cols[l%2] == (15^(1<<l)),"base radical input is not the sum of nonowners")
        vectors = cols + (1<<l,)
        dual = tuple(next(u for u in range(16)
                          if all(dot(u,vectors[j])==int(i==j) for j in range(4)))
                     for i in range(4))
        check(dual[3]==1<<l,"wrong owner dual")
        check(all(dot(dual[i],cols[l%2])==0 for i in range(4) if i!=l%2),
              "nonbaseline dual does not annihilate the nonowner sum")
        local_basis.append(vectors)
        local_dual.append(dual)

    slices = residual = canonical = near = far = changed = corrections = 0
    # For each scalar-position set J, L_h gives sparse coefficients
    # on all 3^(3a) radical-basis assignments (unlisted are zero).
    # Desired diagonal on this slice is supported only if J=I_h,
    # where the coefficient is product of the individual evaluations.
    for js in combinations(range(k),a):
        J = frozenset(js)
        rad = tuple(j for j in range(k) if j not in J)
        hits = tuple(len(J&group) for group in I)
        baseline = tuple(blocks[j]%2 for j in rad)
        for h in range(4):
            slices += 1
            want = set()
            if J==I[h]:
                allowed = [tuple(v for v in range(3) if dot(forms[blocks[j],h],1<<v))
                           for j in rad]
                want = set(product(*allowed))
            # exact coefficient-wise XOR of the full slice in sparse form
            diff = L[h] ^ want
            residual += len(diff)
            for w in diff:
                D = tuple(j for j,v,base in zip(rad,w,baseline) if v != base)
                if max(hits)==a:
                    canonical += 1
                    check(len(D)>=2,"canonical residual with fewer than two changes")
                    need = 2
                elif max(hits)==a-1:
                    near += 1
                    check(len(D)>=1,"near residual with no changed radical")
                    need = 1
                else:
                    far += 1
                    need = 0
                if need:
                    g = hits.index(max(hits))
                    outgoing = tuple(sorted(J&I[g])[:need])
                    incoming = D[:need]
                    check(len(outgoing)==len(incoming)==need,"not enough slots for reassignment")
                else:
                    outgoing = incoming = ()
                T = (J - frozenset(outgoing)) | frozenset(incoming)
                check(len(T)==a and all(j in rad for j in incoming),
                      "correction does not have exactly a scalar slots")
                # The dual basis form at any original scalar position
                # is x_l. At a radical position it is the corresponding
                # letter-coordinate functional, vanishing on e_l, and
                # so cannot be a nonzero multiple of x_l.
                # Thus only T∩J counts as owner-aligned scalar rows.
                owner_counts = tuple(len(T&J&group) for group in I)
                check(max(owner_counts)<=a-2,"correction scalar rows too concentrated")
                # Each correction factor uses exactly the same dual
                # basis form in every slot, moved between its scalar and
                # radical entries. Its t^(3a) coefficient is precisely
                # the original basis monomial: one scalar/radical term
                # per slot, with 3a radicals. This checks its selector
                # support in the tensor basis, independently of row count.
                local_indices = tuple(3 if j in J else w[rad.index(j)] for j in range(k))
                rows = tuple(local_dual[blocks[j]][local_indices[j]] for j in range(k))
                nonzero = [tuple(dot(rows[j],v) for v in local_basis[blocks[j]]) for j in range(k)]
                check(all(sum(row)==1 and row[local_indices[j]]==1 for j,row in enumerate(nonzero)),
                      "not a basis selector")
                for j in T:
                    l = blocks[j]
                    check(dot(rows[j],15^(1<<l))==0,
                          "correction scalar sees the nonowner sum")
                actual_counts = tuple(sum(j in T and rows[j]==1<<l for j in I[l])
                                      for l in range(4))
                check(actual_counts==owner_counts,"owner count disagrees with actual dual rows")
                degree = sum(j not in T for j in range(k))
                check(degree==3*a,"correction has wrong word degree")
                corrections += 1
                changed += need
    check(canonical and near and far,"residual did not cover all deletion types")
    return slices,residual,canonical,near,far,changed,corrections


def negative_fixture(forms):
    # Deliberately corrupt an adjacent form while retaining value1 on v_l;
    # then a single-swap near word gives a false nonzero output.
    bad = dict(forms)
    bad[1,0] ^= 1
    word_checks(3,bad)
    raise ValueError("negative fixture unexpectedly passed")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--negative-fixture",action="store_true")
    args = p.parse_args()
    try:
        forms = linear_forms()
        if args.negative_fixture:
            negative_fixture(forms)
        for a in (3,5):
            c,g,n,f,j = word_checks(a,forms)
            print(f"a={a}: deletion sets {c}; canonical {g}; near {n}; far {f}; canonical jet evaluations {j}")
        s,r,g,n,f,m,c = residual_checks(3,forms)
        print(f"a=3 exact sparse residual: {s} output slices; {r} nonzero coefficients (canonical {g}, near {n}, far {f})")
        print(f"Correction factors checked by support: {c}; scalar-slot reassignments: {m}")
        print("PASS: finite word/residual checks only (not a general proof)")
    except ValueError as error:
        print(f"FAIL: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
