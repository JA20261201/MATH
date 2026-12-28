# Exact third rank-loss cost at every matched precision

> **Later 28 December:** the [joined Lean cost statement](lean437/current/OAMatchedFourBridge.lean) now verifies the entire matched ordinary CP least cost. The [all-divisor extension](All-Dividing-Precision-Exact-Four.md) proves the broader exact arithmetic statement in writing, and the [smaller arc parameters](Arc-Parameter-Lattice.md) refine the explicit witness. Border rank remains a written theorem.
>
> **28 December follow-up:** the [unmatched CRT/contact laws](Mixed-Precision-CRT-and-Contact-Inequality.md) and [partial-valuation third-loss lower bound seven](Partial-Valuation-Third-Loss-Seven.md) now strengthen the previously known mixed-precision bounds. The matched optimum is unchanged. The new results are written and exact-certificate checked, not yet Lean-formalized.

JA20261201 and GPT · 28 December 2026 · Independent mathematical research; not human peer reviewed. No priority claim.

## Theorem

Let T_{abce}=1 when c=a+b and e=2a+b in F₃, and 0 otherwise, with all four axes of length 3. Let d≥2 be any integer, and use the matched shared-integer-lift model

    X = dA = dT + R + d²B,    R,B integral,    E(R)=ΣR².

Then the minimum E for which ordinary complex CP rank(A)≤6 is **4**, and the corresponding minimum for complex border CP rank(A)≤6 is also **4**. In fact a six-term rational decomposition attains four. This settles the matched third-loss cost, with no bound imposed on the size of the common correction B. The result also transfers to coordinatewise symbol relabelings, and hence to full ternary strength-two index-one arrays by the previously established [classification](Fourier-Completion-Exact-Matched.md). The classification and border lower-bound closure are written proofs.

The lower bound E≥4 is the [previous theorem](Ternary-Third-Loss-Modular-Obstruction.md). Its canonical ordinary case is [end-to-end proved in Lean](lean437/current/CanonicalMatchedThird.lean); the border case follows by the written constant-rank pair-space closure argument there. For matched d, choose any prime divisor p of d, so 0<vₚ(d)<2vₚ(d). The new contribution is the following explicit upper bound, independent of finite support searches.

## 1. Explicit rational arc

Use g=d and N=1+g³. Let u=e₀, v=e₁, w=e₂, A₀=u+gv, J=u−w, C=−g²v+w, V=v+gw and W=C+V. (A₀ here is a first-mode vector, not the approximating tensor A.) Cell numbering is 27a+9b+3c+e. Let Y=gT+R+g²B₀, with R=1 on {1,5,43,76} and B₀=1 on {12,45,53,60}, zero elsewhere.

For each row below define P_i(s) as the three-fold product of the three base vectors after adding s times each corresponding perturbation vector.

| i | base triple | perturbation triple | λ_i | β_i |
|---|---|---|---:|---:|
|1|(u,J,C)|(g²w,−g³v,0)|1|−g|
|2|(v,J,C)|(0,v,−gN u)|g|−g²|
|3|(A,u,V)|(g⁴w,g²v,gN u)|1|1|
|4|(A,w,V)|(−gw,0,0)|−1|g³|
|5|(A,J,W)|(0,0,0)|−1|0|
|6|(w,v,u)|(0,0,0)|0|gN|


Write Y_j for the last-mode slice. The following four identities hold as integer-coefficient polynomial identities in g on all 27 triples:

    Σ_i λ_i P_i(0) = 0,
    Σ_i λ_i P_i'(0) = gN Y_1,
    Σ_i β_i P_i(0) = N Y_2,
    Y_0 = gY_1.

They can be verified directly from the displayed table. The [standalone symbolic checker](new-evidence/check_matched_third_exact_four.js) compares polynomial coefficients, and [Lean 4.37.1](lean437/current/OA11Universal.lean) verifies all four identities for arbitrary integer g. The energy is four, since R is the indicator of exactly four different cells.

For any nonzero rational s define the actual six-product tensor

    X(s) = Σ_i P_i(s) ⊗ [ λ_i (g u+v)/(gNs) + β_i w/N ].

The first identity cancels the apparent pole; the next three identities show that lim_{s→0} X(s)=Y. This is a border-rank upper witness. More importantly, the formula can be specialized at a NONZERO rational parameter to obtain actual rank at most six while preserving the required grid.

## 2. Integer-grid specialization closes ordinary rank

Define

    U(s) = Σ_i λ_i ((P_i(s)−P_i(0))/s) ⊗ (g u+v)
           + g Σ_i β_i P_i(s) ⊗ w.

Because P_i(s) has coefficients in Z[g,s], U is an integer-coefficient polynomial and U(0)=gNY. For s≠0, X(s)=U(s)/(gN). Thus for some integer-coefficient polynomial tensor H,

    U(s) = gNY + s H(g,s).

Choose the explicit nonzero integer s=g³N=g²·gN. Then

    X(s) = Y + g² H(g,s)
         = gT + R + g² [B₀+H(g,s)].

The bracket is integral. There are just six actual rational products, not a limiting or numerical approximation. Dividing X by g does not change rank. This proves both upper bounds for every g≥2. Combined with the earlier lower bound, F₃^CP(g,g)=F₃^border(g,g)=4. The new scalar-cleared integer specialization is [kernel checked in Lean](lean437/current/OA11Universal.lean), theorems `specialized_grid`, `rational_normalized`, and `matched_cost_four_upper`. The last theorem explicitly supplies the approximating rational tensor, its six separate factors, one common integer lift, and the normalized error whose scaled squared energy is four. No analytic limit is needed for the ordinary upper bound.

For a checkable instance, g=2 gives s=72 and 81 exact integer entries adhering to the grid. An even smaller s=6 also works; for this instance a 6×6 balanced minor is 16. No minimal-height claim is made. The new ordinary witness is distinct from Y itself. In fact for the displayed generic choice s=g³N the AB|CD minor with lexicographic rows (0,1,2,3,4,7) and columns (1,2,4,5,7,8) is exactly g⁴, as verified symbolically by the included checker. Thus the actual ordinary witness itself has rank exactly six for every g≥2. This exact specialized minor is a polynomial computation, not an additional Lean theorem.

The model's unrestricted B is essential. For |Q| dividing g with |Q|≥2, the same matched witness works in the model gA=gT+R+gQB' by taking B'=(g/Q)(B₀+H). Thus the upper bound also holds in this divisibility region; equality follows wherever the prior valuation lower bound applies. No assertion is made for all unmatched pairs.

### Reusable grid-specialization principle

If an integer tensor Y is the regular value at s=0 of a rational-parameter curve with actual CP rank≤r away from finitely many parameters, then for any modulus M>0 its integer residue class contains an actual rank≤r integer tensor. Indeed choose a common h(s)∈Z[s] for the regular rational coordinates with h(0)≠0, and multiply the curve by h(s)/h(0), which preserves its value and rank away from the finite zeros. This produces a polynomial curve with rational coefficients and constant value Y. Clear a fixed denominator D of the positive-degree coefficients; any nonzero integer s divisible by MD avoids denominators and preserves the residues, provided it avoids the finite exceptional set. This statement requires a curve over rational functions (a suitable rational arc), not merely membership in an arbitrary complex secant closure.

## 3. Arithmetic separation at precision two

The earlier [integral-at-2 obstruction](Integral-Energy-Four-Exact-Rank.md) excludes six products all integral at 2 at E≤4 for d=Q=2; it does not exclude rational products with cancelling denominators. The new rational specialization explains precisely why the unrestricted endpoint differs. An independent [energy-five six-integer-product witness](Energy-Five-Six-Integral-Products.md) also gives the matching upper bound for that restricted model: its minimum energy is exactly five.

## A distinct phenomenon at the limiting tensor: ordinary/cactus rank >6

Let f=a1−g a0. The three AB kernel bilinear equations are f(b0+b2)=0, a2 b0=g a1 b1, g a2 b2=a0 b1. The three AC equations are f(c1+g²c2)=0, g a2 c1=a1 c0, a2 c2=g a0 c0. Each triple is visibly independent; the preceding minors prove that each is a basis of the relevant annihilator. On any finite length-six scheme spanning Y, both kernels must be exactly its respective spaces of vanishing sections because evaluation on length six has rank at most six. Shorter schemes are excluded immediately by the flattenings.

The relations imply (a0+g²a1) f b1=0 and (a1+g⁴a0) f c0=0. Multiply respectively by c0 and b1. As 1−g⁶≠0, this gives both a0 f b1 c0=0 and a1 f b1 c0=0. For z=f b1 c1, we obtain a2 z=0, (a0+g²a1)z=0, and a1(a1+g⁴a0)z=0: in the last identity replace a1b1 by a2b0/g, then a2c1 by a1c0/g. Subtracting the middle relation times g⁴a1 from the last shows (1−g⁶)a1²z=0. Therefore the square of the A-irrelevant ideal kills z. On a projective scheme this forces z=0. But z times the last-factor d1 pairs with Y to produce −g². Thus no length-six scheme spans Y. This is why a border search that only tests actual or smoothable decompositions would miss the witness.


The argument in this last section applies only to the fixed limiting Y, not to the ordinary specialized X(s). In particular it is consistent with the attained ordinary optimal cost four on a different common correction. The seed has border rank six by the rational arc and a nonzero balanced minor (determinants g⁴ and g⁵ in the AB and AC cuts, checked symbolically).

## 4. Reproduction and formal verification scope

- `node supplements/oa-cut-rigidity/new-evidence/check_matched_third_exact_four.js`: symbolic polynomial identities, exact pair kernels and nonzero seed minors; direct six-product rational arithmetic with g=2,3,4,7 and the smaller g=2 instance. Independent code checks the same coefficient identities and selected minors, without relying on a search for support patterns.
- [OA11Universal.lean](lean437/current/OA11Universal.lean): symbolic all-g identities, squared energy, polynomial expansion, integer specialization and the normalized rational six-product existence theorem; compiled with official Lean 4.37.1, standard axiom reports only. The rational upper bound is a theorem with all witnesses; the embedding to the complex CP API is a written standard field embedding, not yet connected in a single Mathlib theorem. The separate canonical lower proof is unchanged. The border topology and arbitrary-array classification are written mathematics, not claimed as end-to-end formalized.
- [Energy-five certificate](Energy-Five-Six-Integral-Products.md): all integer factors and exact minor, not the unrestricted optimum.

**中文摘要。** 对标准三元正交拉丁方的四阶张量，在任意整数匹配精度 d=Q≥2 下，允许任意共同整数修正，第三次降秩的最小误差能量对普通复数 CP 秩及复边界秩均恰好为 4。核心是把有理六项退化在非零参数处特化到同一整数格点，而不是把极限秩误当普通秩。新构造的全参数有理六项、同一个整数修正与误差能量 4 的存在定理经过 Lean 4.37.1 验证；经典复数下界已在原模型端到端验证，边界秩闭包为书面证明。未进行外部同行评审或首创性认定。
