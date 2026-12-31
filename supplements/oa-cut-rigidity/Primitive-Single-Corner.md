# Weighted ternary pencil: the first primitive singular pivot

**JA20261201 and GPT · 30 December 2026 · Independently reviewed written mathematics, not end-to-end Lean or human peer reviewed.**  
Baseline: [Cycle21A, commit 5bd3abfbe41c1dee00b750007c582977af049028](https://github.com/JA20261201/MATH/blob/5bd3abfbe41c1dee00b750007c582977af049028/supplements/oa-cut-rigidity/Cycle21-Weighted-CRT.md). No priority assertion.

## Scope and theorem

Let D_i=(i,i,i), E_i=(i,i+1,i−1), O_i=(i,i−1,i+1), indices modulo 3; we identify words with basis tensors. Put
T=φ⊗Σd_i D_i+ψ⊗Σ(b_i E_i+c_i O_i), B=Πb_i, C=Πc_i.
For a fixed prime power q=p^ν, ν≥1, call **every** integral four-tensor X congruent to T entrywise modulo q a lift. R and BR below are complex ordinary and border rank. Assume the three d_i are p-units, exactly one b_i and exactly one c_j are p-nonunits, and the other four are units. The exceptional indices need not coincide. This is a primitive stratum: the entire ψ slice has unit entries, yet neither chirality is a triple of units.

**Claim.** min_X R(X)=min_X BR(X)=6 if B=C modulo q, and 7 otherwise.
The statement includes p=2, p=3, ν=1, zero weights and nonzero weights of unequal valuations. If extra unused output letters are present, project for the lower bound and pad with zero for the upper bound.

For q=8, d=(1,1,1), b=(2,1,1) and c=(6,1,1), the two products fail only at the last digit: the minimum is 6 modulo 4 but 7 modulo 8. Both products are nonunits, so the previous unit-chirality criterion does not cover either modulus. This does not solve more singular supports or the unrestricted small-error optimization.

## Coordinate changes

Every E_i and O_j agree in exactly one slot (the same shared letter a). Cyclically rotate the ordinary slots until it is the first, then subtract a from every ordinary letter. This coordinate permutation preserves the family (cyclically rotating a permutation of 0,1,2 preserves its chirality) and sends the two exceptional words to E_0 and O_0 respectively. Thus b_1,b_2,c_1,c_2 are units. If necessary interchange the last two slots to swap the entire b and c triples; this preserves B=C and allows v_p(b_0)≤v_p(c_0), with v_p(0)=∞.

Local changes of unit scales simplify the **lower bound only**. Work over L=Z_(p), set r_i=b_i/c_i for i=1,2, v=(1,r_2^{-1},r_1), u_1=b_1/v_2, u_2=b_2/v_0, u_0=1. Scale first-slot vectors by u_i^{-1} and second-slot vectors by v_j^{-1}. The four unit chiral weights become 1, leaving normalized weights b=(A,1,1), c=(F,1,1); the diagonal entries remain units. This transformation is exact over L and invertible over C. Both products are divided by the same p-unit (Πu_i)(Πv_j); in particular A−F is a unit multiple of B−C. Write congruences in L; integral-to-local changes do not require any new lift to exist.

## Six-term upper in the balanced case

Work in R=Z/qZ with the original weights after permutation but **before** the preceding scaling. Use the same r_1,r_2 and v; set u_i=b_i/v_{i+1} for all i. This last u_0 need not be a unit. The identity B=C yields c_0=b_0 r_1 r_2 in R, and thus
u_i v_{i+1}=b_i and u_i v_{i−1}=c_i for all i. No division by b_0 or c_0 occurred.
Choose integral lifts of u,v. In Z[t]/(t³−1), define
H_ijk=[t^0](u_it^i v_jt^j t^k), a_i=u_i v_i as integers.
Evaluation at the three distinct complex cube roots shows R(H)≤3 (the coefficient functional is their average). H is zero off the D,E,O words and equals a_i on D_i. Then X=Σ(d_iφ−a_iψ)⊗D_i+ψ⊗H is integral, congruent to T mod q and uses at most six terms. Undo the coordinate permutation. This also covers b_0=c_0=0 mod q, including ν=1. In any case at least one of the two good 9×6 cuts below has a unit 6×6 minor, giving universal BR≥6. For an **unbalanced** tuple use the same construction without imposing B=C. It already fits all three b entries, both c_1,c_2 and the diagonal; its stated O_0 coefficient is u_0v_2. Add the one integral decomposable tensor (c_0−u_0v_2)ψ⊗O_0 to correct it. This gives an all-cases seven-term upper without invoking a prior complex classification. None of our lower-bound arguments supposes that an arbitrary lift is sparse.

## All-lifts lower in the unbalanced case

Suppose A≠F (mod q). Set t=min(v_p(A),v_p(F))=v_p(A). Then 1≤t<ν even if one input weight is 0. Set h=p^(ν−t). For each ordinary slot k omitted from a pair, flatten X to a 9×6 matrix M_k, with columns indexed by (omitted letter,φ/ψ). At T the three φ columns are supported on distinct diagonal pairs. Each ψ column uses one E_i and one O_j whose shared letter is the omitted coordinate; its two projected rows are private to that column.

For k=2,3 (slot numbers 1,2,3), the two exceptional words are never paired. Each ψ column therefore has an available unit row. Together with the diagonal this gives a unit 6×6 pivot for the actual lift. For k=1 it is only ψ_0 whose two entries are nonunits. Replace *this single column of M_1(X)* by that column divided by p^t. It is supported integrally over L: all its off-target entries are in qL, and its two target entries are A+qδ,F+qδ'. The new column has a unit in the row (1,2) since ν>t. The two remaining ψ and the three φ columns together with it have a unit 6×6 pivot modulo p. **This is a normalization of a flattening image, not a rank-preserving elementary operation on the entire four-tensor.** All three cuts have rank 6 over Q; normalized columns have the same rational span as the original.

Let K_Q consist of the 27 ordinary words z whose every pair-fiber lies in the corresponding rational image. Let K=K_Q∩L^27, so K is free saturated over L, and its rank is the dimension of its image in F_p^27. If BR(X)≤6 then the rank of K must be at least 6: along a sequence of six-term tensors approaching X, all three cuts have rank 6 eventually. Their six independent pair products in any one cut give independent triple products after restoring the nonzero third factors (apply the six dual functionals for the independent pair products). The span of the six triple products lies in all pulled-back pair images. Fixed-rank continuity of the images, compactness of the complex Grassmannian and closed incidence give a six-plane at X. Restricting the rational image equations to C does not change their nullity. We will show that the reduction of K has dimension at most 4.

For the pair indexed by E_i and O_j, retain their two nonshared slots and replace their one shared slot in both words by any chosen letter l. Call the new words P,N. At either *good* cut, for every z∈K,
    b_i z_N−c_j z_P = 0 modulo q.
Indeed a pair-fiber in the rational image has L coefficients in the unit-pivot column basis, and each original column obeys this functional modulo q.

At cut k=1 the paired words have i=j. In the L basis just normalized let λ_l be the coefficient of the weak column in z's first-index-l fiber. For all l:

* i=0: A z_(l21)−F z_(l12) = 0 modulo q, not merely modulo h. On the normalized weak column, cross multiplication gives (A(F+qδ')−F(A+qδ))/p^t ∈qL. On each other column the relation holds mod q.
* i=1,2: the corresponding normalized weight difference z_N−z_P lies in qL+hλ_l L, hence is zero modulo h. This is because all strong columns obey it mod q, and the weak column has O(h) entries at both off-corner rows. This is not initially a full-q assertion.
* For l=0 those last two relations *are* at full q: a good-cut relation at the all-distinct words (i,j)=(0,1) gives A z_102−z_012=0 mod q, so z_012∈p^t L. In the exact normalized first-index-0 column expansion, the (1,2) row gives z_012=(A/p^t+hδ)λ_0+qη; all other columns have entries divisible by q at that row. The parenthesis is a unit because v_p(A)=t<ν. Hence λ_0∈p^t L. This uses the **actual lifted** columns and integrality of their basis coefficients.

Here is the **full table** for the 18 two-equal slots. A three-digit string denotes z at that index. Each displayed equality is modulo q unless marked [h]; there is no division by p in this table.

| multiset | edge 1 | edge 2 | edge 3 | pivot z_* |
|---|---|---|---|---|
| 001 | A·100=010 | 001=F·100 | 010=001 | 100 |
| 002 | A·200=002 | 020=F·200 | 002=020 | 200 |
| 011 | A·101=011 | 011=F·110 | 110=101 [h] | 101 |
| 022 | A·220=022 | 022=F·202 | 202=220 [h] | 220 |
| 112 | A·121=F·112 | 211=121 | 112=211 | 112 |
| 122 | A·221=F·212 | 212=122 | 122=221 | 212 |

In each row (A−F)z_*∈qL. For 011 and 022 multiply the weak equality by F before using the strong equations, since Fh∈qL; for 112 and 122 the other edges allow substitution; the first two rows use the strengthened l=0 cut. Since v_p(A−F)<ν, z_*=0 modulo p, and all three entries vanish modulo p (h is divisible by p). 
At the six distinct words, every edge relation holds at least mod p, including both kinds at cut k=1. Edges from E_0 to O_1 and from E_1 to O_0 force z_E0=z_O0=0 mod p. All four remaining words are tied by the four K_2,2 edges of unit weights. Only one scalar plus the three isolated all-equal coordinates can remain. This gives rank K≤4, contradicting six. With the universal upper 7 from the baseline, ordinary and border minima both equal 7.

## Further extension and limits

The preceding prime-power theorem glues with the baseline mixed-CRT theorem: suppose d_i are units at every prime and, for each p^ν||Q, either one chirality consists of units (the baseline stratum) or exactly one entry in each is a nonunit (this stratum). If a new singular local factor is unbalanced then its local lower excludes every global rank-six lift. If all tests pass, take the baseline algebra λ=1 and the u,v table above at every balanced singular factor, alongside the baseline balanced/sparse choices at its regular factors. Undo local translations and slot permutations *on the argument arrays* of ℓ(f_i g_j h_k) before gluing; permuting slots is legitimate by commutativity and associativity. The diagonal compensators permute likewise. CRT all integral table coefficients exactly as in Cycle21A. At least one good local cut gives BR≥6 even if no single cut is good at all primes. No new theorem is asserted for all singular patterns; multiple weak columns can obstruct this argument.

Separate routine corollary: if every b_i,c_i contains a common factor p^a (1≤a<ν), divide the whole ψ output slice of any lift by p^a and take common modulus p^(ν−a). When any covered regular or primitive local theorem applies to the resulting weights and d_i units, its lower bound holds; all its rank-six uppers fix φ exactly, so rescaling ψ back gives a lift at the original modulus. If the entire ψ slice vanishes mod q, the minimum is 3 by the diagonal slice lower bound and the literal diagonal upper. Do not confuse this output-content observation with the singular-pivot proof above.

No human peer review, platform publication, or end-to-end Lean claim is made here.


## Reproduction and checks

Run `python3 -IB check_single_corner.py`. The independent graph construction verifies all 18 entries in the triangle table with their required precisions. Across 202 finite fixtures at q=2,3,4,5,8,9,16,25,27, the 36 balanced cases each produced a literal integral six-term construction matching all 54 residues and at least two rank-six cuts; for the 166 unbalanced fixtures the kernel-reduction dimension was four both on the literal tensor and on a seeded dense integral perturbation. A targeted q=8 test gives residual 4 mod 8 on a neighboring edge in the *single* weak cut, showing why pretending that edge is known at full precision is not a valid shortcut. The independent reviewer separately reconstructed the six rows and supplied the direct seven-term upper above. None of these finite checks by themselves prove the theorem.



The nine scoped declarations in [SingleCorner.lean](../../lean/SingleCorner.lean) verify the weak-column identity, recovery of neighboring precision, and the triangle arithmetic; they were strictly compiled and independently replayed with the Lean 4.37.1 kernel. The full rank and lattice statement is not claimed to be formalized. The nontrivial contribution is the primitive stratum in which neither chiral triple is a unit triple, rather than the routine removal of a common factor. The [prior-work comparison](Cycle21-Weighted-CRT.md#6-relation-to-earlier-work-and-independent-review) for the base result also applies here; no broad priority claim.
