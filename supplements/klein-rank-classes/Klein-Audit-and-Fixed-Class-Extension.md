# Klein four: independent audit and fixed-class small-grid improvement
## 克莱因四元群：按固定残差分类，而不是断言每个提升有相同的秩

**Status.** Written proof plus independent, exhaustive finite arithmetic for the explicitly parametrized residuals, and one scoped Lean module (not an end-to-end formalization). No peer review, sharp threshold or global priority claim. See the verification log for the precise extent of each calculation. A tensor rank here is over the complex numbers; the lattice and all corrections are over the integers.

### What is proved

Take the multiplication tensor in the labeled group basis of `G = C₂ × C₂`, with `T[x,y,z] = [x+y+z=0]`. For an integer `Q≥2`, put `X = D + QT + Q²B`, where both `D` and `B` are integral. The two problems, and their two different thresholds, are:

1. **Complete optimal-energy set, all integer Q≥64.** The minimum squared Frobenius norm of `D` among those admitting an `X` with all three unfolding ranks ≤3 is exactly 64. There are exactly 49,152 labeled minimizing residual arrays. No quotient by automorphisms and no counting of different lifts of one residual.
2. **Minimum genuine tensor rank, for each prescribed residual.** Of these 49,152 arrays, 16,896 have minimum ordinary rank = minimum complex border rank = 4 over all integral corrections. The other 32,256 have both minima 5. Every upper construction obeys the three unfolding bounds; every lower bound holds without them. The all-lift proof already gives this at all integer Q≥64. An additional finite-coefficient argument below extends the *same rank split for this prescribed family* to **every integer Q≥13**, and to **Q=5,7,9,10,11**. We do **not** infer energy optimality or exhaustiveness of this family for Q<64.
3. The universal statement in the second result is a **lower bound for every correction**, not equality for every correction. For example the monomial free direction `−c₂ ⊗ c₃ ⊗ c₁/2` (remaining axis trivial, leading signs negative) has a rank-5 canonical projection for all Q≥2 but a different integral correction of rank at most 4. For Q≥64 both 4 and 5 are thus witnessed for one fixed minimizing residual. In fact the unrestricted corrections form a Zariski-dense integer lattice translate. A rank-at-most-six secant has affine dimension ≤6(4+4+4−2)=60<64, so unrestricted corrections of border rank ≥7 also exist in each prescribed class. These need not satisfy the unfolding constraints.

### Where the proofs are

- [Energy and transfer through Q=64](Klein-Modulus-64.md), §§1–5, and [extremizers](Klein-Extremizers.md), §1. The older threshold 251 printed in the latter is superseded by the former.
- [All-lift classification](Klein-All-Lift-Classification.md), §§2–6. The projection onto the hyperplane with identity coordinate zero has an integral section and yields an **exact reduction of the minima** to a 3×3×3 congruence class; the correction is not frozen to the canonical projection. The class attaining 4 in the single-cycle case may require a different integral core and complex simultaneous diagonalization. No claim that all rank-4 decompositions are rational.
- [Two illustrative lifts](Klein-Sharp-Grid.md) and [their distinct ranks](Klein-Extremizers.md), §3. These are examples, not proofs of the all-lift classification.

**Closure of the four-axis step in the cutoff proof.** Let `K_i=ker D_i ∩ T_i⁻¹(im D_i)` and choose linear rational lifts `D_i α_i(v)=T_i v`. The cutoff argument proves all `K_i` nonzero. In Walsh coordinates, `T` is diagonal. For `v∈K_i,w∈K_j` with distinct slots, contracting the lift against the other kernel gives coordinatewise product `vw=0`. Contracting against both lifts gives `(α_i v)w = v(α_j w)`; the two sides have disjoint support, so both vanish. Consequently each lift avoids the other occupied supports, and `α_i(K_i)∩K_i=0` by injectivity of `T_i`. If all four coordinates were occupied by three nonempty sets, a singleton axis would have no room for an independent lift. There is exactly one unoccupied axis; each occupied set is a singleton. Thus, after indexing, `D_i c_i=0`, `D_i u=m_i c_i⊗c_i`. Integrality and `u≡c_i (mod 2)` force nonzero even `m_i`. Their three orthogonal components cost `4Σm_i²`. At most 64 allows only `m_i=±2`; the complementary half-integer entries then cost at least another 16. Equality forces the eight-entry Boolean truth-table description with 24 axis assignments and eight sign triples. The fixed kernels of all arrays recover the assignment.

**Checks on the improved transfer gate.** Vanishing four-minors imply divisibility by Q of each leading determinant coefficient, including for composite Q. An exceptional mode of residual rank four cannot have only two covered labels because its corresponding two-column minors are bounded by 32. With three labels, a second 3-minor would already exceed the energy available after reserving eight rows for the fourth column. With four labels, few nonzero maximal minors force 13 collinear rows, contradicting the singular-value product bound. A rank-three exceptional mode with three or more labels analogously forces 9 signed-identical rows; scaling the remaining target column gives the strict Gram determinant contradiction in §3.2. For an exceptional mode with two labels the modular kernel need not be a line over the field: the primitive-kernel/Bézout statement Q | gℓ(w) in §3.3 handles composite Q. Two exceptional modes already exhaust the Walsh axes; one exceptional mode gives the contradiction Q | 4a with 0<4|a|<64 in §3.4. These infinite implications are written mathematics and are **not** consequences of numerically sampling Q.

### A shorter independent finite certificate and improved range for the fixed family

Use the physical core on the three nonidentity indices in every mode; below `D,T,B` are restricted to this core. For first-mode slices `Z₁,Z₂,Z₃`, let `K(Z)` be the classical 9×9 alternating block matrix with first row of blocks `(0,Z₃,−Z₂)`, and set `Ω(Z)=det K(Z)`. A rank-one tensor contributes matrix rank at most 2. Thus Ω vanishes at complex border rank ≤4, without needing the converse.

Write `Ω(D+zT)=c₀+c₁z+c₂z²+…`. The independent script constructs the physical entries (rather than verifying the symbolic formula in the Walsh basis). It checks the following full table. A two-cycle residual has both Walsh coefficients at positions 2 and 5 nonzero. The single exceptional case is a one-cycle truth table on the four-position affine support `{1,2,4,7}` or its opposite `{0,3,5,6}`. “Gradient content” is the positive gcd of *all 27 physical first derivatives* of Ω at that D.

| Rank K(D) | abs(c₁) | Information at order 2 | Number |
|---|---:|---|---:|
| 6 | 0 | c₂=0 (zero-cycle) | 6,912 |
| 7 | 0 | c₂=0 (single, fixed slot) | 9,984 |
| 7 | 0 | abs(c₂)=8 (single, exceptional) | 3,072 |
| 8 | 16 | 16 divides c₂; gradient content 8 | 18,432 |
| 8 | 48 | 8 divides c₂; gradient content 24 | 6,144 |
| 8 | 64 | 16 divides c₂; gradient content 32 | 4,608 |

Here c₀=0 in all classes. At rank 7 each first derivative vanishes, because all 8-minors vanish. The coefficient c₂ in the exceptional single-cycle row is consequently unchanged on adding z²B. If Ω(D+QT+Q²B)=0, then Q divides 8. This excludes all Q≥13 for that row.

At rank 8 put h=gcd of the gradient. At order 2 the effect of arbitrary integral B is to add `dΩ_D(B)∈hℤ` to c₂. Therefore vanishing forces both `Q | c₁` and
```
gcd(Q,h) | (c₁/Q + c₂).
```
In these three rows both h and c₂ are multiples of 8. The only possible divisors Q≥13 of |c₁|=16,48,64 are 16,24,32,48,64. All are multiples of 8, while 0<|c₁|/Q≤4. The second condition therefore fails in every such case. This is the additional small-grid argument, uniform over arbitrarily large integer corrections. For Q in {5,7,9,10,11}, neither the first nor the exceptional single-cycle divisibility condition holds.

For the remaining rows, explicit constructions in the all-lift proof give ordinary rank ≤4 at every Q≥2. The degree-four equation in §5 of the cutoff note has derivative of absolute value 16 at each of the prescribed D, in the T direction, and constant zero; those derivative identities only require their explicit contractions, not a lower bound on Q. Thus border rank ≤3 would force Q|16. The only exceptional grid in Q≥13 is 16. For this grid the checker finds, for each of the 16,896 candidates, at least one nonzero entry modulo 256 of
```
L₂ adj(L₁) L₃ − L₃ adj(L₁) L₂,
```
using coordinate slices and allowing slot permutations of `D+16T`. Such an entry is unchanged modulo 256 by an integer `16²B` correction. It vanishes on border rank ≤3: it vanishes for actual three-term decompositions with invertible slice factors by diagonal commutation, and for the entire closure by polynomiality. This excludes the last case. The upper bound 5 on all rows and the specialized four-term construction for the first two rows hold for every Q≥2 by §§4–5 of the all-lift proof. These arguments give exactly the two minima claimed, without assuming that the determinant equation alone produces an ordinary decomposition.

### Reproducibility and significance

Run `python3 verify_klein.py` (stdlib only). `--quick` uses one axis order only; full output is saved in [verification.log](verification.log). The complete run covers 49,152 distinct 64-integer residuals, their norms and 4,718,592 physical contraction identities; all first and second Koszul profiles; all relevant 27-coordinate gradient contents; every Q=16 quartic obstruction in the two rank-four families; and 2,496 rank-one slice tests over representative moduli. Coefficients are exact balanced digits of an integer determinant evaluated at 2³²: Hadamard bounds each coefficient by (5+3)⁹ < 2³¹. Rank computations use exact integer elimination; gcds of the gradient use the rank-one adjugate from two primitive rational-kernel generators and one exact 8-minor. The computation is exhaustive over **the parametrized finite family**, not a search through all B or all integral arrays in the ball. The written transfer proof and all-Q constructions are essential.

**Formal subcertificate.** [KleinRankClassCertificates.lean](KleinRankClassCertificates.lean) imports only Std. All seven declarations passed strict Lean 4.37.1 compilation and separate leanchecker replay; [validation log](KleinRankClassCertificates-validation.log). They certify the unit-pivot outer-product lift at the matrix-entry level, the four Boolean class counts computed from the 256 Walsh spectra, the labeled count arithmetic, and the finite-divisor / second-order integer exclusions. The Boolean census and bounded divisors are axiom-free; the other proofs use at most the standard axioms reported. These results **do not** formalize the structural energy gate, the tensor-to-core reduction, the physical determinant profile, or the full rank theorem.

The exterior flattening and commutation equations are **classical**. Relevant primary context: [Landsberg–Manivel, Generalizations of Strassen's equations](https://arxiv.org/abs/math/0601097), and [OpenAI, Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md) for two-error approximation. The potentially distinctive content is the exact labeled classification, the obstructions uniform over integral corrections, and the attainability construction in this single-copy Klein lattice. A targeted search did not identify the identical classification; it is not a proof of priority.

**中文摘要。** Q≥64 时，在使三个矩阵展开秩都不超过 3 的条件下，误差平方和最少是 64，所有最优残差恰有 49,152 个。对每个残差分别允许任意整数修正，16,896 个的最低普通秩和最低复边界秩都是 4，另 32,256 个都是 5。这里数的是标号残差，不是修正矩阵，也不是说同一残差的所有提升都同秩。把这 49,152 个残差事先固定下来，这个 4/5 分类甚至对每个整数 Q≥13 都成立；但尚未证明 Q<64 时不存在更便宜的残差或其他同价残差。未经同行评审。
