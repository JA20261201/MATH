# Sharp Smith envelope of the kernel-gluing filtration

**Status.** Written proof; no end-to-end Lean certification or research-priority claim. This concerns how two integral kernels fit inside their rational direct sum, not a solution of the rank-drop problem. It builds on the exact gluing identity of Cycle 17 and the method of filtrations in Cycle 15.

Let `A` be any endomorphism of a finite free abelian group Λ, let `d` be a nonzero integer, and set C=A+dI. Write K_i=ker(A^i), K_0=0, L=ker C, and s=rank L. Put S_i=Λ∩((K_i⊗Q)⊕(L⊗Q)), G_i=S_i/(K_i+L), h_i=rank K_i−rank K_{i−1}. The sum is direct because C is invertible on K_i⊗Q (scalar d plus nilpotent). Write λ₁≥λ₂≥⋯ for the lengths of the rational Jordan blocks at eigenvalue zero, padded by zeros. Thus h_i=number of λ_j≥i.

**Theorem.** Fix any depth p≥0. For each prime ℓ, write the ℓ-primary cyclic factor orders of G_p as ℓ^{a₁},ℓ^{a₂},… with nonincreasing exponents, padded by zero. For every integer t≥0,

    a₁+⋯+a_t ≤ v_ℓ(|d|) · Σ_{j=1}^{min(t,s)} min(p,λ_j).        (1)

For every admissible partition λ and integer s≥0, a single integral matrix with those rational data attains equality for *every* p,t,ℓ. In particular, writing g_p=|G_p|,

    g_i/g_{i−1} divides |d|^{min(s,h_i)};                          (2)
    g_p divides |d|^{Σ_{j≤s}min(p,λ_j)}.                          (3)

With λ=(4,1,1), s=2 and p=3, (3) bounds the order by |d|⁴, compared with |d|⁵ from the minimum of the prior global order bounds. This improves the envelope for possible gluing indices; since g_p occurs in the *denominator* of the analytic torsion bound, substituting this upper envelope there does **not** give a stronger upper bound on torsion. Instead, the exact Cycle 17 transfer formula yields the sharp lower bound |ker φ_p| divisible by |d|^{Σ_{j>s}min(p,λ_j)} for φ_p induced by A^p on cokernels.

### Proof of the inequalities

Projection onto L⊗Q modulo L embeds every G_i into (L⊗Q)/L≅(Q/Z)^s. Indeed a representative with integral L-component has integral K_i-component. These injections identify G_{i−1} as a subgroup of G_i. Each G_i is finite, as K_i+L has full rank in S_i. A finite ℓ-subgroup of (Q/Z)^s has at most s generators (its ℓ-torsion embeds in (Z/ℓ)^s).

For i≥1 consider x↦Cx on S_i. It takes values in K_i since the L-component dies, and induces a map on G_i with target K_i/(K_{i−1}+CK_i). Its kernel is exactly G_{i−1}: one inclusion follows from C(K_{i−1}⊗Q)⊆K_{i−1}⊗Q. For the reverse inclusion suppose Cx=u+Cw with u∈K_{i−1}, w∈K_i. Invert C on K_{i−1}⊗Q to obtain y in that space with Cy=u; x−w−y then belongs to L⊗Q, and x−w∈S_{i−1}. Also K_i/K_{i−1} is free of rank h_i by saturation and C acts on it by d because AK_i⊆K_{i−1}. Consequently

    G_i/G_{i−1} embeds in (Z/|d|Z)^{h_i}.                         (4)

For the ℓ-part of (2), (4) bounds the exponent and generator number of this quotient. It is also a subquotient of the ℓ-part of G_i, which has at most s generators. A subgroup or quotient of an r-generated finite abelian ℓ-group needs at most r generators: use ℓ-torsion for subgroups and images of generators for quotients. Thus its order divides ℓ^{v_ℓ(d) min(s,h_i)}. This proves (2), hence (3) on multiplication.

For (1), let H be the product of the largest t cyclic ℓ-factors of G_p. Intersect H with the nested G_i (0≤i≤p). Every graded piece embeds in the ℓ-part of (4) and is a subquotient of H. Therefore its order divides ℓ^{v_ℓ(d) min(t,s,h_i)}. Multiply over i and count the boxes in the first min(t,s) rows and first p columns of the Jordan diagram. For p=0 or s=0 the group is trivial; for |d|=1 all groups are trivial.

### One integral matrix attains the whole envelope

Pair the longest min(s,number of zero blocks) chains with one −d eigenline each. For a paired chain of length m use the free abelian group R=Z[X]/(X^m(X+d)) and A=multiplication by X. The rational Chinese remainder decomposition has exactly one length-m zero block and one −d eigenline. For 0≤i≤m one has

    K_i=X^{m−i}(X+d)R,    L=X^mR,    S_i=X^{m−i}R.

The kernel assertions follow by polynomial divisibility; for S_i use the rational direct sum and the fact that a monic power of X divides an integral polynomial over Q only when it divides it over Z (and work with the unique integral representative of degree ≤m). Evaluation at −d maps S_i onto (−d)^{m−i}Z, has kernel K_i there, and maps L onto (−d)^m Z. Hence G_i≅Z/|d|^iZ on this block. For i≥m, K_i=K_m, so the order stabilizes at |d|^m. Unpaired chains are ordinary integral nilpotent Jordan blocks and unpaired eigenlines are scalar −d; neither produces gluing. The construction has dimension Σλ_j+s; additional dimensions, if desired, can be filled by scalar integers different from 0 and −d. Gluing commutes with finite direct sums, giving

    G_p ≅ ⨁_{j≤s} Z/|d|^{min(p,λ_j)}Z

for the constructed matrix. Thus (1), (2) and (3) are simultaneously sharp. No restriction on nonzero rational generalized eigenspaces is needed for the upper bounds. Attainability specifies only the zero Jordan partition and the dimension of the −d eigenspace; it does not prescribe all the remaining rational data or an entrywise norm budget.

### Why partial sums matter

Entrywise domination is false. For d=2 take A on V_Q⊕W_Q (both dimensions two) with A|V=2J₂ (one nilpotent Jordan block), A|W=−2I. Use the full lattice Λ={(u/2,v/2):u,v∈Z², u≡v mod 2}. It is stable under A. Its intersections with V and W are the ordinary copies of Z², so G₂≅(Z/2)². Here the extremizing exponent list at ℓ=2 is (2,0), while this example has (1,1). This also shows that maximizing the order need not determine the Smith factors.


### Independent reproduction and formal boundary

[The exact checker](check_gluing_smith.py) tests 189 extremal constructions and 168 mixed integer matrices, 1428 depths in all. It verifies primary factor bounds by exact arithmetic; tests do not replace the proof. [Cycle18GluingBoxes](../../lean/Cycle18GluingBoxes.lean) checks the partition identity for arbitrary decreasing lists (including empty/padded cases). The full Smith envelope and its simultaneous sharp construction are written mathematics.

[Cycle18GluingGrade](../../lean/Cycle18GluingGrade.lean) proves the abstract graded quotient maps and shifted denominator identity; these interfaces are not the complete Smith factor theorem.
