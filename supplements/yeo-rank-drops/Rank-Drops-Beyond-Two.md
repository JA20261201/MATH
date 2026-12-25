# Beyond two rank drops in arithmetic matrix approximation

JA20261201 and GPT — public research note, 2026-12-25 (UTC+8). Mathematical proof independently reviewed. The new main lower bound, equality and attaining constructions have now been checked in Lean 4.34.1 in the original integer and real error models. Not peer reviewed; no priority claim. See VERIFICATION.md for exact scope.

## Why this question

Junho Yeo, [The First Two Rank Drops under a Norm Error and a Divisible Error](https://hexagonmath.org/pdf/2612.05691v1), Theorem C and §9 (p.17), proves the optimal path lower bound when the corrected matrix is nonsingular. The final section explicitly leaves the comparison with singular corrected matrices open for three or more lost ranks. We address that precise question over a range that grows with precision. The source PDF labels the manuscript v1.1, dated 22 December 2026; the Hexagon record is identified by 2612.05691v1.

This is not merely a new tensor example. It extends a published, independently stated matrix rank problem, uses the same error model as OpenAI's [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), and removes an actual obstacle in the prior proof. The older exact identities, congruence-class rank-lift result and disjoint-path construction are credited below.

## Statement

Let b,q be positive integers, d=2^b, Q=2^q, N=dQ, and t=ceil(q/b). For n>=k>=1 let

```math
F_k(n;b,q)=\min\{\|A\|_F^2:A,K\in\mathbb Z^{n\times n},\
\mathrm{rank}_{\mathbb R}(dI_n+A+NK)\le n-k\}.
```

This is exactly Yeo's squared grid-unit error d^2 E_k^2. No height constraint is placed on K.

**Theorem (formally verified finite-parameter extension).** For all n,b,q,k as above,

```math
F_k(n;b,q)\ge k\min\{t,2d\}.
```

Consequences:
- If t<=2d and n>=k(t+1), then F_k=kt. In particular, arbitrary k, including k>=3, are covered; this removes the singular-matrix loophole in that parameter range.
- If t<=2d and t<d², equality F_k=kt holds **if and only if** n>=k(t+1).
- If b=1 (d=2), then for every q,k,n, F_k>=k min(t,4). For t>=4 the exact value is 4k in every dimension n>=k. For t<4, the equality condition is the preceding path condition. Thus the entire lower-bound and attainability-at-that-bound question at b=1 is settled.
- For b>=2 and t>2d, this gives a lower bound, not the anticipated full k min(t,d^2) bound. The exact costs when disjoint paths do not fit are not determined by that strict inequality alone.

## Prior results used

Write C=dI+A and h(C) for the number of Smith factors divisible by N, counting zero factors. Yeo Lemma 4 states that the minimum rank among C+NK is n-h(C) and h is additive on direct sums (N is a power of 2). Theorem C, equivalently Lemma 5 summed over components, says that if C is nonsingular then \|A\|_F^2 >= t h(C). It applies without a budget restriction. Equality for at least one rank drop requires disjoint signed paths of length t. These two results are prerequisites, not claims of this note. Theorem C is reported formalized by Yeo. A separate [Zenodo supplement](https://doi.org/10.5281/zenodo.25507291) includes its Lean sources; the relevant original declarations (in particular path_rigidity, smith_iff and the determinant/rank tools) have now been rebuilt at the supplied pinned versions; see evidence/prereq-audit.log.

An earlier related general-rank result is Nilsson, [Rank with unrestricted divisible errors](https://certxiv.org/abs/certxiv:2612.00081v2), Lemma 8 and Theorem 11 (Smith lift and sparse chains under a sufficient inequality). This does not by itself establish the singular-case bound here. The detailed priority comparison remains open.

## Proof

Define the incident squared energy for each i by counting the diagonal once:

```math
I_i=A_{ii}^2+\sum_{j\ne i}(A_{ij}^2+A_{ji}^2).
```

Set c=min(t,2d). We prove \|A\|_F^2>=c h(C) by induction on n, including n=0.

**1. A removable coordinate.** If some I_i>=2d, take a minimum-rank lift of C (Yeo Lemma 4), and delete its ith row and column. The resulting lift is congruent to C' = dI_{n-1}+A', where A' is the corresponding principal submatrix, and has rank at most n-h(C). Therefore h(C')>=h(C)-1. The removed squared energy is exactly I_i. When h(C)>0, induction gives
\|A\|_F^2>=2d+c(h(C)-1)>=c h(C). If h(C)=0 the lower bound is trivial.

If C is nonsingular, use Yeo Theorem C and stop. Hence we need only consider C singular and max I_i<=2d-1.

**2. The forced equality structure.** A nonzero real kernel vector v satisfies Av=-dv. By the triangle inequality, 2|xy|<=x^2+y^2 and integrality,

```math
2d\sum_i v_i^2
=-2v^TAv
\le\sum_{i,j}|A_{ij}|(v_i^2+v_j^2)
\le\sum_i(I_i+1)v_i^2
\le 2d\sum_i v_i^2.
```

The middle inequality uses |a|<=a^2 for integral off-diagonal entries and 2|a|<=a^2+1 on the diagonal. All inequalities are equalities. For each i with v_i nonzero, I_i=2d-1, A_ii=-1 (the sign follows from equality in the first inequality), and each nonzero incident off-diagonal entry is +/-1. Equality term-by-term in the quadratic bound forces |v_i|=|v_j| across every nonzero off-diagonal entry. Thus the nonzero support of v is a union of isolated weakly connected components of the directed graph of off-diagonal entries.

On one such component, conjugating C by diagonal signs sign(v_i) makes every nonzero off-diagonal entry -1, since -A_ij v_i v_j=|A_ij v_i v_j|. The diagonal is d-1. The kernel equation now implies that each row has exactly d-1 off-diagonal entries. Since each incident energy is 2d-1, every column has exactly d-1 off-diagonal entries as well.

Let this component have ell vertices, ell>=d>=2. Its signed-conjugate block is

```math
C_0=(d-1)I_\ell-P,
```

where P is the 0-1 adjacency matrix of a loop-free (d-1)-in/out-regular weakly connected directed graph. Its squared residual energy is d ell.

**3. Rank and Smith count of the component.** The directed graph is strongly connected: the set of vertices reachable from any one vertex is closed under outgoing edges, and summing the equality of indegrees and outdegrees over that set shows it has no incoming edges either. Weak connectivity forces the set to be the whole graph. The maximum principle for real solutions to C_0 w=0 now gives that w is constant: at a maximizing vertex it must equal the average of its out-neighbors, so each successor is also maximizing, and reachability finishes the argument. Hence rank(C_0)=ell-1.

For t>=2, choose a nonzero (ell-1)-minor. Each row of C_0 has squared norm (d-1)^2+(d-1)=d(d-1)<d^2, so Hadamard implies that this minor has absolute value strictly less than d^(ell-1). Exactly one Smith factor is zero. Let h_0=h(C_0)>=1. The product of the nonzero Smith factors divides every (ell-1)-minor, and N^(h_0-1) divides that product. Equivalently, take a minimum-rank lift from Yeo Lemma 4, restrict to the same minor, and apply Yeo Lemma 1 to its rank deficit h_0-1. Either argument gives

```math
N^{h_0-1}<d^{\ell-1}.
```

Since t>=2 implies q>b, N>d^2, and since ell>=2, we get 2h_0<=ell (immediate for h_0=1; otherwise 2(h_0-1)<ell-1). Thus d ell>=2d h_0. If t=1, the trivial h_0<=ell yields d ell>=2h_0, already strictly larger than c h_0 when h_0>0.

Delete this entire isolated component from A and C. Although the original correction K need not be block diagonal, Lemma 4 gives h(C)=h_0+h(C_rest). Induction on the smaller component complement gives the lower bound c h(C_rest). The component itself costs at least c h_0. This establishes the theorem. No assumption of nonsingular C was made in this branch.

**4. Attainment and strictness.** For t<=2d and n>=k(t+1), use k disjoint blocks of size t+1. Within each block, let A have entries -1 at (i,i+1), and let NK have a single entry -d^(t+1) at (t+1,1). This entry is divisible by N because bt>=q. The resulting matrix annihilates the column (1,d,...,d^t)^T; its leading t-square minor is upper triangular with diagonal d, so rank is exactly t. It costs t per lost rank. Pad by unchanged identity blocks.

For t<2d, the singular branches in the proof are strict above t h(C): in step 1 any removal costs at least 2d>t, and in step 3 a nonempty isolated component costs at least 2d h_0>t h_0 for t>=2 (the t=1 estimate is also strict). Thus any pair attaining kt with t<2d has nonsingular C, h(C)=k, and the exact equality description in Yeo Theorem C forces k disjoint t-paths; they require n>=k(t+1).

**5. Boundary equality when t=2d and d>=4.** We strengthen the induction to show that equality $`m=t h(C)`$ forces nonsingular $`C`$; the case $`h(C)=0`$ is immediate since then $`A=0`$. In the singular equality structure of steps 2–3, ell>=d>=4 and the stronger inequality $`(b+q)(h_0-1)<b(\ell-1)`$, with $`(b+q)/b>t=2d`$, excludes $`2h_0=\ell`$ (if h_0=1 this is already excluded; otherwise $`2d(h_0-1)\ge2h_0-1`$). Thus deleting a component costs strictly more than $`t h_0`$.

If a coordinate is removed as in step 1, equality forces $`I_i=t`$ and $`h(C')=h(C)-1`$, with $`\|A'\|_F^2=t h(C')`$. By the strengthened induction $`C'`$ is nonsingular, and Yeo Theorem C makes $`A'`$ a union of disjoint signed paths (or zero when $`h(C')=0`$), with operator norm at most 1. Consequently $`\|(C')^{-1}\|_{\mathrm{op}}\le1/(d-1)`$.

After permuting the removed coordinate first, write $`C=\begin{pmatrix}d+a&u^T\\v&C'\end{pmatrix}`$. Singularity requires the Schur complement $`d+a=u^T(C')^{-1}v`$. But
```math
|u^T(C')^{-1}v|\le\frac{\|u\|\|v\|}{d-1}
\le\frac{t-a^2}{2(d-1)}
<d-|a|\le|d+a|.
```
The strict inequality follows from
```math
2(d-1)(d-|a|)-(t-a^2)=(|a|-(d-1))^2+d^2-1-t>0
```
at $`d\ge4,t=2d`$. Contradiction. Thus for every $`t\le2d`$ with $`t<d^2`$, equality is possible only for nonsingular $`C`$, and the disjoint signed path classification proves the asserted if-and-only-if condition.

For d=2,t>=4, setting A_ii=-2 on k diagonal entries and K=0 gives rank n-k and energy 4k. This meets the lower bound for every n>=k.

## Limits and next research task

- The proof does not establish k min(t,d^2) for d>=4,t>2d. It also does not determine the exact cost above the lower bound when the paths do not fit. Those are residual questions.
- The incident bound 2d-1 is sharp, e.g. A=-J_d on d vertices, C=dI-J_d singular. One cannot improve the result by blindly increasing its threshold. With an attached directed chain of unit entries, singular connected examples can have max I=2d and no removable coordinate costing 2d+1. A new argument is needed for that regime.
- We used Yeo's actual definitions and two proven results. The new arguments above were reconstructed and independently reviewed. The accompanying Lean package explicitly proves the new steps and instantiates all geometric/induction hypotheses in the original matrix model. The final entry points RezeYeo.main_real_lower, main_integer_lower, main_paths_exact, main_paths_exact_iff, main_one_bit_exact have compiled with only the standard Lean axioms. The upstream source was separately checksum-verified and its relevant modules rebuilt.
- The goal is the explicit open rank problem in §9, rather than a claim that the entire arithmetic tensor geometry direction is new. No complete novelty audit or peer review has occurred.

## 中文摘要

这项研究回答已有论文第17页明确留下的一个问题，而非另造一道题。允许普通误差与模数倍误差时，Yeo 已证明修正矩阵可逆情形的任意降秩下界，但奇异情形原先只完全处理到两次降秩。我们找到了一个补齐该下界的新机制：若奇异矩阵中某行列的误差足够大，就删掉该坐标并按维数归纳；否则所有不等式被迫取等，矩阵的一个连通块必须成为具有固定出入度的有向图拉普拉斯矩阵，可通过秩和整数 Smith 因子精确控制。

当精度比 t=ceil(q/b) 不超过 2d（d=2^b），每下降一阶秩必须付出的最小平方误差至少为 t/d²；只要维数足够，分离的路径构造达到下界。对 b=1（d=2）则覆盖所有 q；若 t>=4，每下降一阶秩成本恰为 1。在更高精度比与较小维数的剩余情形仍有开放问题。新增 Lean 模块已覆盖所陈述结果的原始矩阵模型；正式公开发布尚未进行。

## Exact computational diagnostics

The independent script `validate_incident.py` computes integral Smith normal forms and exact rational ranks. Its attached `validation.log` records 28,561 tested matrices, 317,772 matrix/modulus combinations, 2,903 singular corrected matrices, and 21,203 combinations with singular corrected matrices and modular rank deficit at least three. It also checks 641 equality cases in the range t<=2d,t<d² (nine at t=2d), 168 explicit path-lift rank tests, and 78 explicit diagonal-deletion rank tests. All tests passed. These are finite diagnostics, not a proof of the arbitrary-dimensional theorem. The separate `third-rank-drop-proof.md` gives a second, combinatorial proof of the t=3 lower bound.

For replay of Yeo's prior source, use the versioned Zenodo record above, Lean 4.34.1 and Mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612. Its README describes `lake exe cache get`, `lake build`, `lake env lean Audit.lean`, and `lake env lean --run Replay.lean`. The relevant upstream targets, including ATG.PathRigidity, ATG.Smith, ATG.RankModel, ATG.DetBound, and ATG.Delete, were built. We do not claim to have replayed the entire upstream project or its unrelated results.

**Round 70 unrestricted resource advances.** See [projection entropy and norm comparison](Entropy-Norm-Q33-Comparison.md) for the strictly excluded h≥4.914g at d=4,q=33, and [the strengthened original path ranges](Projection-Entropy-Path-Ranges.md) for exact all-k costs. The previous ratio and path cutoffs are historical sufficient comparisons; neither general q33 nor q32 is closed.

**Round 71 general q33 reduction.** [Joint support–orbit estimate](Joint-Support-Orbit-Q33.md) excludes E≤16h whenever h≥3.965g and h>0. Further [all-base first-excess criteria](Joint-Support-Orbit-Allbase.md) and [generator-localized torsion](Generator-Localized-Torsion.md) enlarge the proved sufficient regimes. These do not close unrestricted q33 or q32.

**Round 72 ideal strong-component theorem.** [Single-null SCCs](Single-Null-SCC-Ideal.md) attain the ideal q32 cutoff under arbitrary directed couplings, including defective eigenvalues, whenever each singular diagonal SCC has geometric nullity one. [Exceptional-primary capped length](Exceptional-Primary-Capped-Length.md), [liftable kernel cross-charge](Liftable-Kernel-Cross-Charge.md), [subcritical Smith reserve](Subcritical-Smith-Reserve.md), and [deficit envelope](Q33-Deficit-Envelope.md) are complementary new resources. The fully unrestricted q32/q33 remain open.

**Round 72 fixed-drop improvement.** [Continuous transfer gap](Q33-Continuous-Transfer-Gap.md) gives q33 exact saturation for k≤12, all dimensions, and the unconditional bound E≥15.91073h. It does not settle all k.

**Round 73.** [Uniform exterior completion](Exterior-Completion.md) proves a dimension bound <177.4R at all precision layers simultaneously for R>0, not a solution of the full conjecture. [Seventeen exact q33 drops](Q33-Twelve-Transfer-Gap.md) and [matched Gram ideal full length](Matched-Gram-Ideal.md) enlarge the proved classes. [Oblique deletion and numerical range](Oblique-Deletion-Numerical-Range.md) strengthens local certificates.

**Round 74 structural improvements.** [Primitive islands](Primitive-Islands.md) and [all-size oblique matching](Oblique-Blocks-and-Boundary.md) sharpen the earlier uniform same-precision representative and its deletion tests; [packed double-null envelope](Packed-Double-Null.md) narrows the local scalar domain without enumerating original matrices. General ideal and first-excess plateaux remain open.

**Round 74 exact rank-drop extension.** [Continuous N20 transfer proof](Q33-Twenty-Transfer-Gap.md) combined with [H21 discrete exclusion](Finite-Residual-Profile-Q33.md) proves F_k=16k through k=29 for arbitrary n≥k at q≥33. All-k proof remains open.
