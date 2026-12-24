English · [简体中文](README.zh-CN.md)

# Arithmetic Tensor Geometry, Tensor Rank with Two Sources of Error, and Finite Graphs

[![Verify](https://github.com/JA20261201/MATH/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/JA20261201/MATH/actions/workflows/verify.yml)

**JA20261201 and GPT** · Independent research · Unreviewed preprints · No claim of priority

## Beyond two rank drops in arithmetic matrix approximation

**Universal analytic plateau (all bases d=2^b≥4):** [adjacent-power entropy](supplements/yeo-rank-drops/Universal-Adjacent-Power-Saturation.md) proves exact saturation for q≥jb+ceil(d² log₂(d+1)), with j=floor(2[ln(d+1)−1/(2(d+1))])−1. An independent [Mirsky perturbation proof](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md) gives the simple sufficient condition q≥bd²+4d. Thus the unrestricted dimension-independent threshold differs from the ideal bd² by at most O(d), uniformly in all bases, without a computational interval search. The [discriminant trace and quotient-chain theorem](supplements/yeo-rank-drops/Universal-Sublinear-Precision-Gap.md) and new [fixed-point refinement](supplements/yeo-rank-drops/Universal-Fixed-Point-Power-Saving.md) improve the additive overhead for b≥300 to O(d^(6/7)b^(-1/7)+b²)=o(d), using [j-fold nilpotent-rank entropy](supplements/yeo-rank-drops/Quotient-Chain-Nil-Entropy.md), wide-bracket rank control, and a self-consistent bound on the actual trace. Neither result proves the ideal finite cutoff or every precision; the sharper specific thresholds below remain. Both arguments are independently reviewed written proofs, not end-to-end Lean.

**Latest unrestricted thresholds:** d=4, q≥35; d=8, q≥202; d=16, q≥1049, for all n≥k. The [higher-power q202 proof](supplements/yeo-rank-drops/D8-Q202-Higher-Power.md) and [q1049 proof](supplements/yeo-rank-drops/D16-Q1049-Higher-Power.md) lower the former q205/q1055 thresholds by three/six bits. Exact interval coverage: 109,817 and 120,073 nodes, zero unresolved, separately audited and replayed. The d16 proof uses a [new spectral certificate](supplements/yeo-rank-drops/D16-Q1047-Normalized-Auxiliary.md) and exact Fourier–Motzkin elimination. [Bounded zero-primary nilpotency](supplements/yeo-rank-drops/Bounded-Nilpotency-Saturation.md) gives d=4, q≥28+2(j−1) for index≤j without Gram invariance. [General higher-power resources](supplements/yeo-rank-drops/Higher-Power-Norm-Entropy.md), [joint multi-power entropy](supplements/yeo-rank-drops/Multi-Power-Joint-Entropy.md), and [optimized d8 spectral coefficient](supplements/yeo-rank-drops/D8-Q202-Normalized-Auxiliary.md) supply new necessary inequalities. [The complete q35 quarter-grid proof](supplements/yeo-rank-drops/Rank-Entropy-FM-Q35.md) exhausts 591,711 exact nodes (zero unresolved), with an independently audited six-batch replay matching the full native histogram. New q34 necessary resources: [norm-rank tangents](supplements/yeo-rank-drops/Strengthened-Norm-Rank-Tangents.md), [joint spectral-trace certificate](supplements/yeo-rank-drops/Joint-Spectral-Trace-Resource.md), and [nested rank-three mixed entropy](supplements/yeo-rank-drops/Nested-Rank3-Mixed-Entropy.md). General d4 q34, d8 q201 and d16 q1048 remain open; numerical relaxed witnesses do not constitute integer-matrix counterexamples. These new matrix proofs are not end-to-end Lean.

**New fixed fourth-drop theorem:** [exact q34 saturation](supplements/yeo-rank-drops/Q34-Fourth-Drop-Saturation.md) gives F₄=64 for every n≥4 and q≥34 (30,682 exact nodes, zero unresolved, native and independent V8 agreement). [Resource interpolation](supplements/yeo-rank-drops/Precision-Resource-Interpolation.md) gives F_k≥floor(16(q−2)k/33)+1 for all n≥k and 4≤q<35. A [rational scalar-relaxation witness](supplements/yeo-rank-drops/Q34-Rational-Relaxation-Witness.md) is **not** a matrix counterexample; a new [filtered +1 primary bound](supplements/yeo-rank-drops/Filtered-Plus-One-Entropy.md) excludes it at the exact zero-leftover-energy boundary. General q34 for arbitrary k remains open. No new Lean theorem count.

**Historical q33 one-unit gap (now closed):** [fixed fourth-drop near-saturation](supplements/yeo-rank-drops/Q33-Fourth-Drop-Near-Saturation.md) proves 63≤F₄≤64 for all n≥4 at q=33; 42,019 exact visits, zero unresolved in the E=62 forest, while E=63 was still open at that stage and is now [excluded](supplements/yeo-rank-drops/Q33-Fourth-Drop-Saturation.md). [Filtered +1 angle-volume bound](supplements/yeo-rank-drops/Filtered-Plus-One-Angle-Volume.md) and [integer nil-angle discontinuity](supplements/yeo-rank-drops/Nil-Filter-Angle-Discontinuity.md) distinguish a robust auxiliary estimate from a genuine obstruction to naive continuity. Neither is a matrix rank-drop counterexample. A [robust nil-angle entropy bound](supplements/yeo-rank-drops/Robust-Nil-Angle-Entropy.md) restores continuity only with additional singular-dispersion control, and is not enough to close q34.

**Fixed fourth-drop q33 closed:** [complete q33 saturation](supplements/yeo-rank-drops/Q33-Fourth-Drop-Saturation.md) now proves F₄=64 for all n≥4 and q≥33. Structural SCC/Gram reductions discharge E=63,s=1 and sharpen s=2; a final 16,415-node exact forest is independently reproduced with zero unresolved. [Near-reducing rank continuity](supplements/yeo-rank-drops/Near-Reducing-Rank-Continuity.md) and a [regularized-determinant angle bound](supplements/yeo-rank-drops/Robust-Nil-Angle-Regularized-Determinant.md) address two distinct obstacles to unrestricted q34. No new combined Lean count; unrestricted q34 remains open. The unrestricted q35 certificate now also has an [independent full-domain V8 replay](supplements/yeo-rank-drops/evidence/q35-independent-full-v8-receipt.json): all 591,711 nodes and histogram match the native run.

**Fixed fifth-drop q34 closed:** [exact fifth-drop saturation](supplements/yeo-rank-drops/Q34-Fifth-Drop-Saturation.md) proves F₅=80 for all n≥5 and q≥34. New structural reduction and exact 48-degree Gram orbit table reduce the remaining branch to precisely the previously verified R=47,H=3 fourth-drop forest; no larger enumeration or unjustified extrapolation. [Three-log nonmonic-resultant Gram resource](supplements/yeo-rank-drops/Three-Log-Gram-Resource.md) improves the universal energy-minus-rank charge at d=4 to >13.186 times algebraic multiplicity, and [averaged Poisson angle bound](supplements/yeo-rank-drops/Robust-Nil-Angle-Poisson.md) strengthens an earlier analytic bound. General q34 remains open; no new Lean count.

**All-drop q34 under a structural rank condition:** [rank-bounded complement saturation](supplements/yeo-rank-drops/Q34-Rank-Bounded-Subclass.md) proves E≥16h for every dimension and drop count if rank X≤R in the orthogonal corrected-kernel split. This includes reducing kernels and arbitrary coupling of components when every −4 strongly connected component has algebraic multiplicity one. Exact native and independent V8 replay: 58,133 nodes, zero unresolved. It rules out substantial subclasses, not general q34; equality is projection deletion. A restricted lower-precision interpolation follows.

**Fixed sixth-drop q34 and q32 fourth-drop progress:** [F₆=96 for all n≥6,q≥34](supplements/yeo-rank-drops/Q34-Sixth-Drop-Saturation.md) via exact structural and common-valuation reductions; the two remaining forests exhaust 9,539 and 27,490 nodes, zero unresolved, independently reproduced. [Fixed fourth-drop q32](supplements/yeo-rank-drops/Q32-Fourth-Drop-Near-Saturation.md) now has 63≤F₄≤64 in all n≥4; E=62 forest 16,517 nodes, zero unresolved, E=63 unresolved. [Riccati spectral-factor angle bound](supplements/yeo-rank-drops/Robust-Nil-Angle-Riccati.md) gives a sharper analytic singular-tail estimate. Unrestricted q34 remains open; no new Lean count.

**General arithmetic resource and limitations of angle methods:** [truncated two-adic root valuations and centered resultants](supplements/yeo-rank-drops/Truncated-Root-Resultant-Resource.md) convert Smith constraints to two simultaneous capped root sums and allow a centered resultant charge, with common-root exceptions requiring explicit checks. [Pointwise singular-tail obstruction](supplements/yeo-rank-drops/Pointwise-Singular-Tail-Obstruction.md) and [full-entropy coefficient benchmark](supplements/yeo-rank-drops/Full-Nil-Entropy-Coefficient-Benchmark.md) show that in real nilpotent relaxations an unscaled positive singular-tail bound cannot have any uniform finite multiplier, and the full standalone linear entropy coefficient must exceed 15 at average energy ≤0.675. These are rigorous auxiliary-method results, not integer-matrix counterexamples to Yeo or new q34 thresholds.

**Fixed seventh-drop q34:** [F₇=112 for every n≥7 and q≥34](supplements/yeo-rank-drops/Q34-Seventh-Drop-Saturation.md). Local integral Gram surplus bounds W≥41 and W≥54 for semisimple multiplicities three and four sharpen the structural reduction. Four independent exact forests cover 59,744 visits, zero unresolved. [Unfiltered nil-column determinant factorization](supplements/yeo-rank-drops/Unfiltered-Nil-Column-Determinant.md) gives a different invariant-subspace volume resource at scale d rather than +1; the numerical relaxation remains feasible under this estimate. No unrestricted q34 proof or new Lean theorem objects.

**Arbitrary local algebraic multiplicity:** [universal local Gram surplus](supplements/yeo-rank-drops/Local-Gram-Surplus-All-Multiplicity.md) proves W≥13a+2 for any integer block with nonempty rows and columns and algebraic −4 multiplicity a≥1, including defective blocks. SCC summation gives W_A≥13a_A+2c. Thus an unrestricted q34 counterexample must have 13a+2c<15s. [Exact correlated-row integration](supplements/yeo-rank-drops/Q34-Correlated-Row-Integration.md) is an independently reviewed extra spectral/trace predicate, not a completed new parameter search. General q34 remains open.

**New q34 structural coverage:** [Kernel discriminant and exact rank volume](supplements/yeo-rank-drops/Kernel-Discriminant-Rank-Bridge.md) proves r₁−R≤ln J for the projection discriminant image J=|4D_K|; q34 is exact for J≤2, for semisimple zero in every support SCC regardless of −4 defect, and for s disjoint singular coordinate principal blocks (including a disjoint-support kernel basis). Also F_k≥min(16k, floor((512k+32)/33)+1) globally at q34. Ordinary independently audited proofs; unrestricted q34 and wider fringe remain open.

**Kernel-lattice torsion penalty and exact localization:** [nonorthogonal gluing and skew-volume lower bound](supplements/yeo-rank-drops/Kernel-Discriminant-Torsion-Penalty.md) subtracts a rigorously derived kernel discriminant charge from the first unfiltered transfer; the former rational relaxed witness is now exactly excluded, while other points remain unexcluded. [Sparse-coordinate residual localization](supplements/yeo-rank-drops/Sparse-Residual-Localization.md) confines the residual to O_d(R) coordinates even for arbitrary dimension. The [explicit integral quotient](supplements/yeo-rank-drops/Localized-Integral-Quotient.md) depends only on localized blocks and preserves finite high-factor counts with a loss of at most b bits. Independent proof audits and native/V8 exact point diagnostic agree; no unrestricted q34 proof or extra Lean count.

**[Complete three-drop lower bound on the quarter grid](supplements/yeo-rank-drops/Q31-Closure.md)** · [Reproduction and Chinese summary](supplements/yeo-rank-drops/README.md) · [Lean verification](supplements/yeo-rank-drops/VERIFICATION.md#q31-closure)

For $`b=2,k=3`$, every positive integer $`q`$ and dimension $`n\ge3`$ satisfy $`F_3(n;2,q)\ge3\min(\lceil q/2\rceil,16)`$. Thus $`q\ge31`$ has exact cost 48 in all dimensions; for $`q\le30`$ the lower bound is attained whenever the three paths fit. This closes the specific d=4,k=3 lower-bound question from Yeo §9. The general b,k problem and exact costs in path-insufficient dimensions remain open. The last matrix proof is independently reviewed written mathematics with exact arithmetic and row-envelope certificates; it is not yet an end-to-end Lean proof.

For arbitrary $`d=2^b,Q=2^q,t=\lceil q/b\rceil`$, the [first theorem](supplements/yeo-rank-drops/Rank-Drops-Beyond-Two.md) gives $`F_k\ge k\min(t,2d)`$, equality characterization below the cap, and all-precision lower bounds/attainment at b=1. [High-precision extensions](supplements/yeo-rank-drops/High-Precision-Extensions.md) establish a dimension- and codimension-independent saturation threshold. [Precision interpolation](supplements/yeo-rank-drops/Precision-Interpolation.md) gives, among other things, the path range $`d=8,b\mid q,t\le56`$ and the full lower bound for normal integral residuals and real spectra with semisimple zero. The additional original-model strict inequality $`F_k\ge2dk+1`$ for $`b\ge2,q>2bd`$ is end-to-end Lean verified.

**Further general progress:** [uniform saturation and structural reductions](supplements/yeo-rank-drops/Uniform-Saturation-and-Structure.md) improve the unrestricted all-k sufficient plateau to $`d=4,q\ge39`$, $`d=8,q\ge209`$, and $`d=16,q\ge1060`$. The same work proves a cumulative-tail SCC composition theorem (exact lower if b divides q or q≥bd², under the stated singular-block class), a minimal-counterexample projection-removal obstruction, and a full lower bound for cores with d-annihilated torsion plus arbitrary one-ended signed unit forests. New matrix energy identity verified in Lean; general matrix and group arguments remain written proofs. [Stacked-volume refinement](supplements/yeo-rank-drops/Stacked-Volume-Threshold.md) further lowers the unrestricted d=4 threshold to $`q\ge38`$ for every k and n≥k. [General stacked-volume refinement](supplements/yeo-rank-drops/General-Stacked-Thresholds.md) further lowers the uniform thresholds to d=8,q≥206 and d=16,q≥1056. [Filtered stacked-volume refinement](supplements/yeo-rank-drops/Filtered-Stacked-Thresholds.md) improves these to d=8,q≥205 and d=16,q≥1055. The central scalar logarithmic bound is now Lean-verified. [Joint two-multiplier interval proof](supplements/yeo-rank-drops/Joint-Volume-Interval-Certificate.md) now lowers the unrestricted d=4 threshold to q≥37 for all n≥k. The exact integer interval checker exhausts 137,003 nodes without unresolved boxes, independently audited. This is a computer-assisted written proof, not a complete Lean theorem. [Semisimple-zero theorem and q36 obstruction](supplements/yeo-rank-drops/Semisimple-Zero-and-Q36-Obstacle.md) now give the lower sufficient thresholds d=4/q≥36, d=8/q≥199 and d=16/q≥1036 in that subclass, and a small-nilpotent-rank extension. The exact q36 scalar relaxation witness is not a matrix counterexample. [Discrete structural reductions](supplements/yeo-rank-drops/Discrete-Structural-Reduction.md) bound candidate strongly connected supports at fixed real nullity and exhibit failure of rounded block-tail subadditivity. [Cyclotomic spectral charge](supplements/yeo-rank-drops/Cyclotomic-Spectral-Charge.md) improves the d=4 semisimple-zero subclass to q≥34 and strengthens the small-nilpotent-rank bound. [Further nilpotent-primary subclasses](supplements/yeo-rank-drops/Nilpotent-Primary-Subclasses.md) and [SCC composition](supplements/yeo-rank-drops/SCC-Primary-Composition.md) give q≥34 under the stated local primary hypotheses, with arbitrary cross-block couplings. [Norm-aware truncated torsion](supplements/yeo-rank-drops/Norm-Aware-Truncated-Torsion.md) now proves the ideal saturation q≥bd² for d=4,8,16,32,64 under the Gram-invariant generalized-zero or stated local SCC hypotheses, without a degree restriction, and semisimple zero alone at q≥29 for d=4. [Richer cyclotomic bound](supplements/yeo-rank-drops/Rich-Cyclotomic-Spectral-Charge.md), [bounded-orbit valuation bound](supplements/yeo-rank-drops/Bounded-Orbit-Threshold.md), and [positive-gap obstruction](supplements/yeo-rank-drops/Cyclotomic-Method-Gap.md) give complementary arithmetic and methodological results. [Rank–norm dual proof](supplements/yeo-rank-drops/Rank-Norm-Dual-Q36.md) now improves the unrestricted d=4 saturation to q≥36 (all n≥k), via the norm-aware estimate and exact coverage of 432,501 parameter nodes. The [valuation-residual local criterion](supplements/yeo-rank-drops/Valuation-Residual-Block-Criterion.md) covers additional defective local primary blocks and arbitrary triangular coupling; a new [cyclotomic trace inequality](supplements/yeo-rank-drops/Cyclotomic-Trace-Resource.md) gives a fourth rigorous resource bound for the next precision. [Stronger trace bound](supplements/yeo-rank-drops/Cyclotomic-Trace-Strong.md), [optimized spectral coefficient](supplements/yeo-rank-drops/Q35-Normalized-Spectral.md), and [joint entropy / LP resources](supplements/yeo-rank-drops/Joint-Entropy-LP-Resources.md) give independently verified stronger necessary inequalities for q35. [Composed-resultant trace](supplements/yeo-rank-drops/Composed-Resultant-Trace.md) further strengthens the trace resource to 261/400 and identifies its near-optimality obstruction. [Exceptional-orbit tradeoff](supplements/yeo-rank-drops/Exceptional-Orbit-Trace.md) bypasses the universal trace ceiling by using valuation slack on the exceptional factor: the effective LP coefficient is .665 after an exact variable adjustment. At that historical stage q35 was still open; the [completed q35 proof](supplements/yeo-rank-drops/Rank-Entropy-FM-Q35.md) now establishes unrestricted d=4,q≥35 with exact cost 16k, all n≥k. The full general conjecture remains open.

Chronological proof notes: [wider three-drop interval](supplements/yeo-rank-drops/Three-Drop-Refinement.md), [terminal chain](supplements/yeo-rank-drops/Terminal-Chain-Obstruction.md), [two-kernel exclusion](supplements/yeo-rank-drops/Two-Kernel-Exclusion.md), [one-kernel trace](supplements/yeo-rank-drops/One-Kernel-Trace-Obstruction.md), and [q=31 closure](supplements/yeo-rank-drops/Q31-Closure.md). The pinned Lean 4.34.1 package now has 36 modules and 267 distinct theorem objects checked in a separate kernel replay; only the stated theorems, matrix polynomial-transfer kernel (including the noncommuting transpose multiplier), a concrete scalar stacked-volume inequality, and conditional arithmetic lemmas are formalized, not the complete latest written matrix proof. Its replay is separate from default repository CI.

## Simultaneous-cut rigidity of high-distance code tensors

[Paper](supplements/oa-cut-rigidity/Simultaneous-Cut-Rigidity.md) · [中文摘要](supplements/oa-cut-rigidity/研究摘要.md) · [Lean verification and reproduction](supplements/oa-cut-rigidity/VERIFICATION.md) · Unreviewed preprint

For any finite high-distance support of even order $`2k\ge4`$ whose projection on each $`k`$ coordinates is injective, write $`A=T+QB+R/d`$ with integral $`B,R`$. Let $`d=a^b,Q=a^q`$ for any integer base $`a\ge2`$. The minimum ordinary complex CP rank is exactly the support size if $`q>b\ge1`$ and $`\sum R_x^2<3`$. Under $`q>2b`$, the same result holds with $`\sum R_x^2<4`$. Both are verified end-to-end in Lean 4.19.0, including the four-site case, in a separate pinned supplement. The OLS3 application gives minimum rank 9 at one fewer fractional bit with the original error budget; the previous matched-grid lower bound is separate.

## Directed triangles and the Caccetta–Häggkvist conjecture

[New paper](CH-Three-Extra.md) · [中文论文](CH-Three-Extra.zh-CN.md) · [Unequal parts and finite orders](CH-Finite-and-Unequal.md) · [Previous paper](CH-Three-Parts.md) · [Earlier partition results](CH-Partitions.md) · [Lean sources](lean/README.md#directed-triangles) · [Verification](FORMAL-VERIFICATION.md#directed-triangles)

Does minimum outdegree at least $`N/3`$ force a directed triangle in a nonempty oriented graph on $`N`$ vertices? **We prove special cases. The general three-part problem and the full conjecture remain open here.**

### Three parts with arbitrary arcs between them

Vertex transitivity is internal to each indicated part. Its automorphisms need not preserve any cross arcs.

- **[Two arbitrary vertex-transitive parts plus one or two vertices](lean/CHSmallThird.lean)** suffice, with no internal expansion, common order or common degree required. The extra vertices may be adjacent in either direction.
- **[Three arbitrary extra vertices](CH-Three-Extra.md)** suffice if either interior expands by its degree, has prime order or has fewer than 28 vertices. This covers the nonexpanding 16-vertex example paired with any nonempty transitive interior. The [large-order proof](lean/CHBothQuotients.lean) starts at $`N=66`$. The [all-order corollaries](lean/CHThreeExtraAllOrders.lean) use the separate finite result below.
- **[No expansion assumption on either part](lean/CHBothQuotients.lean)** is needed for orders $`4q,5q`$ with $`q\ge7`$ odd and divisible by neither 7 nor 13. In the remaining case both interiors must decompose. One admits a quotient of order 4, 7, 10 or 13.
- **[Two vertex-transitive interiors plus three arbitrary vertices, through order 98](lean/CHThrough98.lean).** The orders and degrees may differ and neither interior needs to expand. The independent result below covers orders through 65. [Two seven-vertex quotients and the size test](lean/CHThrough74.lean) cover 66 through 74. A [common successor and counts at two vertices](lean/CHCutReduction.lean) exclude all seven candidates from 75 through 98. The reduced numerical test accepts $`64+32+3=99`$. Its conditions are only necessary.
- **[An arbitrarily large third part](lean/CHArbitraryThird.lean)** works under two inequalities. For sizes $`m,n,t`$ with $`t>0`$, the first part is nonempty and vertex-transitive of degree $`r`$, the second has internal outdegree at most $`s`$ and the third has arbitrary interior. It suffices that $`m+3t\le2n`$ and $`3s+2(m-3r)+4t\le n`$. An [infinite family](lean/CHLargeObstruction.lean) uses the 16-vertex example inside the first part. The three orders are $`48t+16,42t+8,t`$ and a boundary in the first part falls five short of its degree. [A verified orientation](lean/CHLargeExample.lean) attains the threshold.
- **[Nearly equal parts](lean/CHRounded.lean)** may vary in size and regular degree together. If the largest has order $`q=\lceil N/3\rceil`$ and degree $`r`$, a part smaller by $`j`$ can have degree up to $`j`$ lower, subject to a boundary bound. A [divisor test](lean/CHWeakArithmetic.lean) handles vertex-transitive interiors. For orders $`3r+u`$ with $`1\le u\le3`$, failure of expansion by the degree in triangle-free vertex-transitive parts has an [exact characterization](lean/CHLex.lean).

### Finite orders without a partition

**[All orders through 65](supplements/ch96a/Finite.lean)** are covered, as are orders through 187 for $`N\equiv1\pmod3`$ and through 125 for $`N\equiv2\pmod3`$. This includes every 48-vertex instance. The proof combines [lexicographic squaring](lean/CHPower.lean) with [Anders Houlberg's degree bound](https://aixiv.online/pdf/2612.09102v1). The default check covers the [conditional transfer](lean/CHFiniteTransfer.lean). A [separate Lean 4.36.0 check](supplements/ch96a/check.sh) includes the external proof.

### Other proved cases

- **[Three equal parts](lean/CHFullDegree.lean)** of size $`m`$ with common internal indegree and outdegree $`r`$ suffice if each part [expands by $`r`$](CH-Three-Parts.md). This holds at **every common degree**. For vertex-transitive parts of prime order the expansion follows automatically. Even a vertex sending no arcs to one of the two other parts is allowed.
- **[Three parts of size $`3r+1`$](lean/CHCeiling.lean)** with vertex-transitive interiors of degree $`r`$ need only the cap of $`r+1`$ outgoing arcs per vertex into each part. Both marked directions and the large-subset condition of the earlier three-part proof can be dropped. [A lower bound per destination](lean/CHThreeBalance.lean) also works for unequal sizes and in certain cases with up to five parts.
- **[The second-neighborhood theorem](lean/CHSeymour.lean)** gives triangles when the minimum indegree also reaches $`N/3`$. The [appendix](CH-Three-Parts.md) credits the original arguments and describes the independent Lean formalization.
- **[Two vertex-transitive parts](lean/CHParts.lean)** may have unequal sizes and arbitrary arcs between them. A separate degree-sequence criterion requires symmetry in only one part.
- **[Any finite number of vertex-transitive parts](lean/CHFlow.lean)** works if each part selects a second part and every vertex of the first has at least $`N/3`$ out-neighbors in their union. A [different criterion](lean/CHLift.lean) uses marked directions between equal parts and [detects](lean/CHApply.lean) a [three-layer family](lean/CHSharp.lean) that defeats separate tests on pairs.

## Tensor rank with two sources of error

How many rank-one terms does it take to represent a table if we allow two kinds of error? One must be small. The other may be large, but every entry must be an integer multiple of $`Q=2^q`$. The tensor papers study how the minimum rank depends on the precision of the grid, the error budgets and the structure of the table.

[Start with the Latin square model](Latin-Square-Tensor-Rank.md) · [Lean coverage and verification instructions](FORMAL-VERIFICATION.md) · [Versions and archives](#versions-and-archives)

## Reducing the rank of the original XOR table

[Paper on unscaled targets](Unscaled-Rank-Saving.md) · [Main theorem in Lean](lean/Unscaled.lean) · [Entrywise integer checks](check_unscaled.py)

**With $`L=1`$, three-bit XOR goes from 8 terms to 7, and four-bit XOR from 16 to 15.** The target is the original table of zeros and ones. The construction uses higher-degree terms to produce an integer correction, then rounds the output vector of each rank-one term separately. The two input vectors in each term remain identical.

More generally, consider a target of dimension $`D=l(r+1)`$ that admits a diagonal decomposition over the rationals, with $`r\ge3`$. The Lean theorem `Saving.NoScale.unscaled` proves that the unscaled target attains the optimal asymptotic orders of correction height and error simultaneously. For every $`q\ge6`$ there is an approximation with at most $`lr`$ terms. For all sufficiently large $`q`$, its complex CP rank and complex border rank are both exactly $`lr`$.

| Quantity for the unscaled target | Bound |
| --- | --- |
| Height of the integer correction | $`\Theta(Q^{1/r})`$ |
| Minimum relative error at the critical height | $`\Theta(Q^{-1/r})`$ |
| Minimum fractional bits needed to attain both orders | $`2q/r-O(1)\le p_{\min}\le\min(q,3\lceil q/r\rceil)`$ |

**Finite precision.** [Section 4 of the paper](Unscaled-Rank-Saving.md) gives parameters with a fixed number of extra bits. They guarantee relative error below $`1/2`$ for three-bit XOR from $`q=24`$ onward and for four-bit XOR from $`q=43`$ onward. These thresholds are sufficient. At $`q=43`$, the four-bit correction height is about $`1.64\times10^{65}`$. The main theorem is fully formalized. The [verification guide](FORMAL-VERIFICATION.md#rank-saving-law) details which finite-precision corollaries Lean covers.

## Why the earlier interpolation formulas require scaling

[Minimum scale for weighted Walsh interpolation](Weighted-Walsh-Interpolation.md) · [Lower bound](lean/RankSavingWeighted.lean) · [Construction and asymptotic bounds](lean/RankSavingFour.lean) · [Exact checks](check_weighted.py)

For four-bit XOR with 15 terms, weighting both inputs and allowing odd denominators in the interpolation nodes reduces the fixed scale to **1/27 of the original factor**. The minima below apply only to the three specified interpolation formulas. Rounding the output vectors changes the formula and removes this restriction.

| Interpolation formula | Minimum integer scale for three bits, 8 to 7 terms | Minimum integer scale for four bits, 16 to 15 terms |
| --- | ---: | ---: |
| Unweighted, dyadic rational nodes | 45 | 42,567,525 |
| Weighted, dyadic rational nodes | 45 | 14,189,175 |
| Weighted, arbitrary rational nodes | **45** | **1,576,575** |

The four-bit construction with rational nodes satisfies the grid and integer-correction constraints for all $`q\ge32`$. The resulting tensor has complex CP rank and complex border rank 15. **For these parameters the relative error first falls below 1 at $`q=307`$.** Section 4 gives the finite-precision calculation. Lean verifies both the lower bound on the scale for rational nodes and a construction attaining it. The [general minimum-scale theorem for dyadic nodes](lean/WeightedMinimal.lean) is also verified.

## The cost of saving one term per block

[Paper and proofs](Rank-Saving-Law.md) · [Exact integer checks](verify_rank_law.py) · [Theorems A and B in Lean](RankSavingBlocks.lean) · [Verification scope and instructions](FORMAL-VERIFICATION.md#rank-saving-law) · Unreviewed preprint

How large must the integer correction be to reduce each block from $`r+1`$ terms to $`r`$? For every fixed integer $`r\ge2`$, the paper gives a family of tensors attaining the lower bound on the correction height. For targets with a rational diagonal decomposition, a fixed integer scale independent of precision suffices to achieve all three asymptotic optima under input symmetry.

| Critical correction height | Minimum relative error at that height | Minimum fractional bits under both budgets |
| --- | --- | --- |
| $`\Theta(Q^{1/r})`$ | $`\Theta(Q^{-1/r})`$ | $`2q/r+O(1)`$ |

**Three-bit XOR.** Scaling the target by 45 reduces the term count from eight to seven. Section 6 proves that the scale must be a multiple of 45 within the specified rational-node interpolation formula. This divisibility constraint is specific to that formula.

**Lean 4.37.1 verifies Theorems A and B.** The [general lower bound](RankSavingBounds.lean) applies to complex border rank under input symmetry. The [block construction](RankSavingBlocks.lean) gives an explicit complex CP decomposition. Theorem B establishes optimality for the height and gives upper bounds for the error and number of fractional bits.

Lean also verifies the [XOR corollary for arbitrary bit widths](RankSavingScale.lean) and the [three-bit example and interpolation constraints](RankSavingXor.lean). The target scaled by 45 admits a seven-term construction for every $`q\ge15`$. For all sufficiently large $`q`$, the construction has complex CP rank and complex border rank exactly 7.

## Exact rank for OLS3

Two orthogonal Latin squares of order three define a fourth-order tensor of complex CP rank 9. We require the approximation to lie on the $`1/Q`$ grid. After subtracting the entrywise integer multiples of $`Q`$, the relative Frobenius error must be at most $`1/Q`$.

| Binary precision | Minimum complex CP rank | What is known |
| --- | --- | --- |
| $`q\ge3`$ | **Exactly 6** | A six-term construction gives the upper bound. A computer-assisted proof rules out five terms or fewer. |
| $`q=2`$ | 5 or 6 | Any five-term solution must have a residual in one of four candidate orbits. |
| $`q=1`$ | 5 or 6 | A six-term construction is known. Whether five terms suffice remains open. |

Lean verifies the six-term construction, selected algebraic identities and the modular arithmetic for the final 48 inputs. Formalizing the full lower bound still requires a proof that the preceding enumeration is exhaustive and a derivation of the slice conditions from the tensor-rank bound.

[Paper and proofs](OLS3-Exact-Rank.md) · [Full reproduction package](OLS3-Reproduction.zip) · [Lean certificates and independent checks](OLS3-Verification.zip) · [Verification details](FORMAL-VERIFICATION.md#ols3)

## Other research

Each result below uses the assumptions in its paper. The last column links to the statements verified in Lean.

| Paper | Main result | Lean coverage |
| --- | --- | --- |
| [Rank stability of Latin square tensors](Latin-Square-Tensor-Rank.md) | If the relative error and $`b/q`$ both tend to zero, the approximate rank of a Latin square of order $`D`$ is at least $`(1-o(1))D`$. Here $`b`$ counts the fractional bits of the grid. | [Theorem 1, Lemma 2 and Corollary 3](FORMAL-VERIFICATION.md#latin-square) |
| [XOR tensor rank at equal precision](XOR-Tensor-Rank-at-Equal-Precision.md) | For at least two bits and $`b=q\ge7`$, an explicit construction saves one quarter of the rank-one terms. | [Theorem 1](FORMAL-VERIFICATION.md#xor) |
| [Conics and tensor rank, v1.1](Conics-and-Two-Error-Rank-v1.1.pdf) | At sufficiently high precision, the minimum rank in this family is 3 if the parameter is a sum of two integer squares and 4 otherwise. | [Theorems 1 and 2, Corollary 5 and related results](FORMAL-VERIFICATION.md#conics) |
| [The S₃ multiplication tensor](S3-Precision-Threshold-16.md) | The minimum rank is exactly 6 [from 16 bits onward](S3-Precision-Threshold-16.md). The smallest such threshold is unknown. | [Coefficient identities and error counts for the six-term construction](S3SixTerm.lean) |
| [Lower bound on the integer correction for XOR](Height-Rigidity.pdf) | For two-bit XOR at rank at most 3 and error at most $`4/\sqrt Q`$, the height of the integer multiplier is $`\Omega(Q^{1/6})`$. | None yet |
| [Height, error and precision for XOR tensors](XOR-Height-Tradeoff.pdf) | For a fixed bit width, symmetric inputs and correction height $`H\le10Q^{1/3}`$, the minimum error at rank at most three quarters of the original rank is $`\Theta_n(Q^{-1/3})`$. | None yet |

## Versions and archives

The topic links on this page point to the current drafts. Earlier files keep their original paths so existing references still work. Each archive preserves its own reproduction environment. Automated checks use the source files at the repository root and in the [Lean directory](lean/README.md).

- **Current Lean sources.** The project uses [Lean 4.37.1](lean-toolchain). The [verification script](verify_lean.py) covers 138 modules (22 tensor and 116 graph modules) with 408 axiom reports. See the [reproduction instructions](FORMAL-VERIFICATION.md#rank-saving-law).
- **Latin squares, equal-precision XOR and conics.** These papers share a [Lean 4.37.1 proof archive](MATH-Lean-proofs.zip) and [source verification guide](FORMAL-VERIFICATION.md). The [active OLS3 sources](lean/README.md) have been rechecked with 4.37.1. The original certificate archive retains the 4.37.0 record.
- **XOR tensors.** The archive includes the [equal-precision paper](XOR-Tensor-Rank-at-Equal-Precision.pdf), its [construction checker](verify_xor_rank.py), [sources and scripts for the correction-height paper](Height-Rigidity-source.zip) and [sources and scripts for the precision trade-off paper](XOR-Height-Tradeoff-source.zip).
- **Conics.** The [v1.1 LaTeX source](Conics-and-Two-Error-Rank-v1.1.tex) accompanies the current paper. The [v1.0 paper](Conics-and-Two-Error-Rank.pdf) and [original numerical checks](check_conics.py) remain available.
- **S₃.** The [model and asymptotic proof](S3-Matched-Two-Error-Rank.md) have separate reproduction packages for the [asymptotic lower bound](S3-Rank-Reproduction.zip) and the [sufficient 16-bit threshold](S3-Precision-Threshold-16-Reproduction.zip). The [earlier threshold derivation](S3-Effective-Precision-Threshold.md) is included for comparison.

## Open questions

- **Directed triangles.** Can the result cover three vertex-transitive parts of arbitrary orders and degrees? Even after the [fiber decomposition](lean/CHLex.lean), cross arcs may distinguish individual members of the same fiber.
- **Weighted interpolation.** With arbitrary rational nodes and at least 31 terms, when can the lower bounds for individual primes be attained simultaneously? Without scaling, can we achieve $`2q/r+O(1)`$ fractional bits? Can the fixed scale be removed for general $`r=2`$?
- **OLS3.** Do five terms suffice at either of the first two precision levels? The four orbits at the second level are candidate residuals only.
- **S₃.** What is the smallest precision from which the minimum rank stays at 6?
- **XOR tensors.** For two-bit XOR with symmetric inputs, rank at most 3 and relative error at most $`4/\sqrt Q`$, what is the growth exponent of the minimum correction height? For sufficiently large $`q`$, the [follow-up paper](XOR-Height-Tradeoff.pdf) gives $`cQ^{3/8}\le H_{\min}\le Q/8`$.
- **[The six-point Pasch trade](Pasch-Trade-Fixed-Power-Two-Error.md).** The separation result holds for a fixed number of copies. Does it persist as the number of copies tends to infinity?

## Early OLS3 notes

These notes record earlier constructions and exclusion arguments. The [exact-rank paper](OLS3-Exact-Rank.md) gives the current minimum-rank results.

- [From nine terms to seven](OLS3-seven-terms.md) · [Exact checks](verify_ols3_seven_terms.py)
- [Six terms at the first precision level](OLS3-first-grid-six-terms.md) · [Entrywise checks](verify_ols3_first_grid_six_terms.py)
- [Finite-precision flattening bounds and a second-order counterexample](OLS3-finite-balanced-cut-criteria.md) · [Parity contradiction check](verify_ols3_finite_balanced_cut_example.py)
- [Why three rank-six flattenings do not guarantee a six-term decomposition](OLS3-Residue-Class-Obstruction.md)
