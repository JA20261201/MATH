# Yeo arithmetic matrix rank-drop research

## Current synopsis (25 December 2026)

**Unrestricted q34 complete:** [full quarter-grid theorem](Q34-Unrestricted-Saturation.md) proves F_k=16k for every n≥k and q≥34. The last central ratio root closes in 116,779 exact visits, 58,389 subdivisions, zero pending, independent native/hosted match. Together with the low- and high-ratio domains, this covers all cases. The ideal q32 cutoff and q33 remain open. No new end-to-end Lean theorem.

**Below-q34 progress:** [mixed Smith exponent bounds](Mixed-Smith-Interpolation-Q33.md) yield q33 saturation if at most two high finite factors have exact valuation 35, with no dimension limit, and sharpen interpolation for lower q. [Nonorthogonal nil-energy deficit criterion](Q33-Nil-Energy-Deficit.md) gives another arbitrary-dimensional q33 class without Gram invariance. Independently audited written proofs; q33 unrestricted remains open. [Gram negative-part](Q33-Gram-Negative-Part.md) and [signed Schur nil-deficit](Q33-Signed-Schur-Nil-Deficit.md) give stronger actual nil-energy constraints; reducing kernels with b1≥609/640 now satisfy q33.

**Reducing-kernel q33 complete:** [all-dimensional saturation theorem](Q33-Reducing-Kernel-Saturation.md) when U=0, without limiting X nonnormality or nilpotency index. Analytic high-ratio exclusion and complete low-ratio exact forest: 699 visits, 349 splits, zero unresolved, independent native/hosted match. General q33 remains open; no added Lean count.

**Positive near-reducing q33:** [full normalized .001 rank and energy class](Q33-Near-Reducing-Saturation.md), no extra algebraic defect hypothesis and no dimension cap; 877 exact visits, zero pending. New audited resources: [active rational Gram](Active-Rational-Gram-Nil-Deficit.md), [complementary cross rank](Complementary-Active-Cross-Rank.md), [weighted nil volume](Weighted-Nil-Volume-Propagation-Q33.md), [coordinate chart rank](Coordinate-Chart-Rank-Defect.md), [chart active nil energy](Coordinate-Chart-Active-Nil-Energy.md), [all-power pdet](All-Power-X-Pseudodeterminant.md). No unrestricted q33 result.

**q33 outer rank ratios:** [complete exact proof](Q33-Exact-Outer-Ratio-Certificate.md) for b1≤.9 or b1≥1.12 in arbitrary dimensions, 19,453/57,885 visits, no pending, native/hosted equality. [Sharper compact domain](Q33-Compact-Outer-Domain.md) and [half-resultant active nil deficit](Half-Resultant-Active-Nil-Deficit.md) supply stronger bounds. Central ratio .9<b1<1.12 remains open.

**All-power structural and exact interval resources:** [active Gram nil-energy cancellation](All-Power-Active-Gram-Nil-Cancellation.md) eliminates the actual lattice determinant at every active complement level without orthogonal primary spaces; [signed filtered trace tangents](Signed-Filtered-Transfer-Tangent.md) treats both A±I; [stack concavity and coupled two-rank propagation](Coupled-Stack-Concavity-Tangent.md) reduces two exact local replays from 93/61 visits to 7/3. Independent mathematical audits and exact local diagnostic replays pass; these are not a full q33 central certificate or new Lean count.

**q33 nonpositive trace and low second-rank subclasses complete:** [exact theorem](Q33-Nonpositive-Trace-Low-Second-Rank.md) excludes tau≤0 or b2≤.785 in arbitrary dimensions/drop counts, 2,261/463 exact visits with independent matching replays, no pending. With the outer-ratio theorem only .9<b1<1.12, b2>.785, tau>0 remains. [Lower-trace spectral and all-power lattice-log resources](Lower-Trace-Spectral-Resource.md) supply new independently audited necessary constraints. No extra Lean count.

**q33 nine positive-trace outer shells complete:** [exact partition theorem](Q33-Positive-Outer-Shells.md), 31,959 visits with independent matching exact replays, zero pending; only .95<b1<1.08, .9<b2<1.04, .015<η<.1, 0<τ<.2 remains. [Active Gram log-deficit/nonzero spectrum cancellation](Active-Log-Deficit-Nonzero-Spectrum.md) supplies a new all-power nil rank lower, independently audited with exact scalar verification. No new Lean count.

**New ideal-q32 lattice-curvature criterion:** [kernel-layer lattice curvature](Q32-Kernel-Layer-Curvature-Saturation.md) gives a sufficient q32 subclass without Gram-invariant primary spaces, arbitrary dimension and −4 defect, a q33 tolerance and ideal-precision extensions at d=4,8,16,32,64. [Affine log-deficit endpoint](Active-Log-Deficit-Affine-Shift.md), [coupled stack/lattice tangents](Coupled-Stack-Lattice-Tangent.md), and [positive-trace joint nil entropy](Positive-Trace-Nil-Stack-Joint-Entropy.md) are independently audited resources; seven complete local replays improve 1,013→503 visits. No full q33 claim or new Lean count.

**Three further q33 inner shells complete:** [exact proof](Q33-Inner-Shells.md) excludes high b1, low trace and low η, 11,589 visits, independent matching replays and no pending. Only .95<b1<1.07, .9<b2<1.04, .025<η<.1, .03<τ<.2 remains. General q33 still open.

**Exact nil-power Smith loss and checked conditional algebra:** [nil-power Smith loss](Nil-Power-Smith-Loss-Saturation.md) yields an exact truncated-group identity and strictly enlarges the sufficient q32/q33 classes, with exact integer inclusion and limitation witnesses. [Leftover Smith-factor budget](Nil-Group-Leftover-Smith-Budget.md) and [three-rational-resultant log deficit](Log-Deficit-Three-Rational-Resultants.md) supply audited necessary inequalities. New [curvature algebra](../../lean/KernelLayerCurvature.lean) and [Smith loss algebra](../../lean/NilSmithLossAlgebra.lean) add seven conditional Lean theorem objects, compiled and leanchecker replayed under pinned Lean 4.37.1/Mathlib with standard axioms only. This is not formalization of the underlying lattice/finite-group constructions or a complete q33 theorem.

**All-horizon nil-group budget and interval relaxation diagnostic:** [all-horizon tail Smith bound](Nil-Group-All-Horizon-Tail-Budget.md) generalizes the leftover-factor constraint to every power. [Exact box-relaxation witness and coupled entropy bound](Q33-Interval-Witness-Entropy-Affine.md) verifies a rational point in the weakened interval LP, proves its center is infeasible, and excludes the box with the correlated entropy improvement. Neither an actual matrix counterexample nor a general q33 theorem.

**Bit-level primary profiles and d128 ideal threshold:** [Exact bit-resolved nil torsion](Bit-Resolved-Nil-Torsion.md) strictly improves whole-d truncation on an actual integer q32 criterion witness. [Pointwise matching and polynomial filters](Polynomial-Filters-and-Primary-Profiles.md) control arbitrary rational-primary polynomials, not just nil powers; [integral primary gluing](Primary-Glue-and-Smith-Profile.md) gives a coupling-sensitive exact connecting-map identity and weighted matching bound. [Two-resultant certificate](D128-Two-Resultant-Ideal-Plateau.md) extends ideal q=114688 at d=128 to the specified energy/Gram-invariant and local SCC classes; semisimple zero alone suffices at q=114679. Includes a restricted-class bound for every dyadic d≥128. All 2,800 rational cells verified, plus exact group-profile examples; six [Lean arithmetic lemmas](../../lean/SmithProfileThreshold.lean) independently compiled and kernel-replayed under Lean 4.37.1. Not full group/lattice Lean formalization, not an unrestricted q33 theorem.

The strongest unrestricted all-k sufficient saturation thresholds are **d=4, q≥34; d=8, q≥202; d=16, q≥1049**. [Unrestricted q35](Rank-Entropy-FM-Q35.md) exhausts 591,711 exact nodes with zero unresolved and independently replayed frontier. For d=4,k=3 the conjectured lower bound holds at every precision. The [norm-aware truncated torsion theorem](Norm-Aware-Truncated-Torsion.md) gives ideal saturation q≥b d² for d=4,8,16,32,64, extended to 128 by the new two-resultant certificate, under the specified Gram-invariant/local primary conditions, with arbitrary orbit degree and cross-block coupling in the local class. The [d8 q202 higher-power proof](D8-Q202-Higher-Power.md) and [d16 q1049 proof](D16-Q1049-Higher-Power.md) improve the previous q205/q1055 sufficient thresholds by three/six bits. [Multi-power joint entropy](Multi-Power-Joint-Entropy.md) adds a general simultaneous resource. [Bounded zero-primary nilpotency](Bounded-Nilpotency-Saturation.md) at d=4 suffices from q≥28+2(j−1) for index≤j, including semisimple zero q≥28 and index≤3 at q≥32 without Gram invariance. [General resources](Higher-Power-Norm-Entropy.md). The q34 necessary-resource program now includes [rank-norm tangents](Strengthened-Norm-Rank-Tangents.md), [joint spectral-trace exact certificate](Joint-Spectral-Trace-Resource.md) and [nested rank-three mixed entropy](Nested-Rank3-Mixed-Entropy.md), and the later unrestricted q34 theorem now closes that threshold. The full general conjecture remains open. [Verification](VERIFICATION.md): 36 modules / 267 distinct theorem objects in the latest completed pinned kernel replay; the additional Bernoulli KL scalar module passed separate compilation, not a completed combined replay. New full matrix results remain written or computer-assisted proofs. **Universal analytic plateau:** [adjacent-power joint entropy](Universal-Adjacent-Power-Saturation.md) gives all d≥4 the sufficient precision q≥jb+ceil(d² log₂(d+1)); [independent Mirsky proof](Universal-Mirsky-Saturation.md) gives q≥bd²+4d. Arbitrary dimensions and all k, O(d) overhead above bd². A [stronger analytic proof](Universal-Sublinear-Precision-Gap.md) and [fixed-point refinement](Universal-Fixed-Point-Power-Saving.md) for b≥300 give O(d^(6/7)b^(-1/7)+b²)=o(d) overhead using a [quotient-chain nilpotent entropy lemma](Quotient-Chain-Nil-Entropy.md) and discriminant trace estimate; not the ideal exact cutoff.

**当前结论：** 任意 k 的无条件充分门槛 d=4/q≥34、d=8/q≥202、d=16/q≥1049；q35 已闭合，591,711 精确节点，零未决；d=4、k=3 的全精度下界已证。对 d=4、8、16、32、64、128，指定零主子空间/局部强连通块条件下已达到理想饱和 q≥bd²；d=4 的全局零主子空间幂零指数≤j 子类达到 q≥28+2(j−1)（无需 Gram 不变性；指数≤3 达到 q≥32）。d=8、d=16 门槛较此前 q205/q1055 分别下降三位和六位。并非一般猜想。已完成的独立内核重放为 **36 个 Lean 模块、267 个定理对象**；新增 KL 标量引理单独编译通过，未增加综合重放计数。**全基数解析定理：** 相邻幂及 Mirsky 两条独立解析路线均证明任意 d≥4 的充分饱和阈值距理想 bd² 至多 O(d)，其中简单充分条件 q≥bd²+4d。进一步对 b≥300，已证明附加开销仅 O(d^(6/7)b^(-1/7)+b²)=o(d)。未证明理想有限门槛。以下是按时间顺序保留的各阶段结果。

**Complete three-drop milestone (historical):** [complete three-drop lower bound on the quarter grid](Q31-Closure.md). For d=4,k=3, all positive integer precisions and all dimensions n≥3 satisfy the conjectured lower bound. Exact cost 48 for q≥31; exact path lower for q≤30 whenever paths fit. General d,k and the exact path-insufficient cases remain open. Written proof with independent mathematical audits and exact arithmetic; not yet a full matrix Lean formalization. [Verification scope](VERIFICATION.md).

## 中文摘要

d=4、k=3 时，所有正整数精度与 n≥3 的矩阵中，网格误差平方和已证明不低于 3 min(ceil(q/2),16)。对 q≥31，任意维数精确最小值为 48；q≤30 若容得下三条路径即取等。一般 b、k 仍未闭合。最后一个精度值 q=31 的完整书面证明已独立复核并附精确整数检查；整篇新矩阵证明仍待 Lean 形式化。当时 33 个模块、256 个定理对象通过内核重放，范围详见验证说明。

## Proof development


JA20261201 and GPT · public research note · 25 December 2026 (UTC+8) · Unreviewed, no priority claim.

The actual open question is from Junho Yeo, [The First Two Rank Drops under a Norm Error and a Divisible Error](https://hexagonmath.org/pdf/2612.05691v1), §9 p.17 (singular corrected matrices for k≥3). Our extension gives an arbitrary-k lower bound, exact attainment in a specified finite precision regime, and exact optimality of ordinary diagonal deletion at b=1,q≥4. This is not the entire open question.

**Update:** [Higher-precision extensions](High-Precision-Extensions.md) prove a uniform high-precision saturation threshold and a wider exact interval, with written proofs and exact diagnostics; the new statements are not yet Lean-verified. The first note and its formal proof remain unchanged.

**Further update:** [precision interpolation, normal-residual theorem, and q=25](Precision-Interpolation.md) give stronger independently reviewed written results. [Three additional Lean modules](VERIFICATION.md#high-precision-addendum) prove a strict original-model bound and conditional checks; they do not formalize the new full matrix arguments.

**Three-drop refinement:** [d=4, k=3](Three-Drop-Refinement.md) now has the sharp path lower through q=28 and exact saturation for q≥35 (all dimensions n≥3). The [additional Lean filter and scalar estimate](VERIFICATION.md#three-drop-refinement) are conditional parts of the written proof.

- [Mathematical argument (English and Chinese summary)](Rank-Drops-Beyond-Two.md)
- [Verification scope and commands](VERIFICATION.md)
- [Final original-model Lean entry points](src/YeoMain.lean)
- [Independent clean replay output](evidence/CLEAN-REPLAY.log) · [Separate kernel replay](evidence/KERNEL-REPLAY.log)
- [Prior prerequisite audit](evidence/prereq-audit.log)
- [Finite exact diagnostics](evidence/validation.log) are independent tests, not a substitute for proof.

## 中文要点

这不是自造小问题，而是回应已有数学论文明确提出的困难。原论文的非奇异情形和此前路径构造均受到明确引用；我们补齐的是原本未解决的奇异情形的一段广泛、有限参数范围。实际主定理的形式化不依赖额外的几何假设。25 个新增模块独立复编通过；Lean 内核额外重放了 219 项定理对象，共 310 项新声明。第一版未覆盖更高精度及路径放不下时的精确误差；[后续书面证明](High-Precision-Extensions.md)进一步覆盖多个精度区间，仍有中间范围待攻克，尚未完成新增部分的 Lean 验证。此版本公开发布已验证的阶段性结果，尚未同行评审，不主张首创。

**Terminal-chain refinement:** [terminal nilpotent-chain obstruction](Terminal-Chain-Obstruction.md) moves the exact three-drop plateau at d=4 to q≥33; q=29–32 remain open in the full model. Independently reviewed written proof; [conditional scalar Lean checks](VERIFICATION.md#terminal-chain-obstruction).

**Two-kernel exclusion:** [new written proof](Two-Kernel-Exclusion.md) closes the true-nullity-two branch for q29–32, and therefore settles q30 in this codimension. Remaining q29,31,32 can be obstructed only by true-nullity-one residuals.

**One remaining precision:** [trace and finite row-envelope obstruction](One-Kernel-Trace-Obstruction.md) closes q29 and q32; only q31 remains for the complete lower-bound question at d=4,k=3. Written proof and exact arithmetic, not full Lean.

**General extension:** [uniform saturation and structural reductions](Uniform-Saturation-and-Structure.md) proves unrestricted all-k exact saturation for d=4,q≥39 (improved from 42), and new uniform thresholds at d=8,16; arbitrary SCC coupling with a specified singular-block class, integral projection reduction, and any one-ended signed unit forest attachments are also treated. Written proofs reviewed independently; matrix projection energy identity Lean verified.

**Stacked-volume refinement:** [q≥38 uniform saturation for d=4](Stacked-Volume-Threshold.md) via an orthogonal stacked determinant inequality, independently audited written proof. [Exact scalar certificates](evidence/stacked-volume-constants.py) and [concrete Lean transpose transfer](high-precision-lean/TransposeTorsion.lean) included. Full general threshold remains open.

**Higher-base stacked-volume thresholds:** [general refinement](General-Stacked-Thresholds.md) proves unconditional exact all-k saturation from d=8,q≥206 and d=16,q≥1056. Explicit rational certificates included; complete argument remains written.

**Filter refinement:** [stronger higher-base stacked thresholds](Filtered-Stacked-Thresholds.md) proves d=8,q≥205 and d=16,q≥1055, independent of n and k. The [scalar logarithmic inequality](high-precision-lean/StackedVolume.lean) is Lean-verified; the full matrix arguments are written proofs.

**Joint two-multiplier bound:** [q≥37 unrestricted quarter-grid saturation](Joint-Volume-Interval-Certificate.md) proves the stronger threshold by coupled singular-energy allocation and exact fixed-point interval coverage. Independently audited proof and [reproduction script](evidence/q37-interval-certificate.js). No full general conjecture claim.

**Semisimple-zero and structural reductions:** [new algebraic subclass theorem](Semisimple-Zero-and-Q36-Obstacle.md) covers complex spectra with semisimple 0 at q≥36/199/1036 on d=4/8/16 and proves a small-nilpotent-rank extension. [Discrete structural reductions](Discrete-Structural-Reduction.md) bound strongly connected counterexample candidates and show direct rounded-tail block charging fails. Neither proves unrestricted q36.

**Cyclotomic and primary-subspace refinements:** [q≥34 in the d=4 semisimple-zero subclass](Cyclotomic-Spectral-Charge.md), [Gram-invariant zero-primary and conditional bounds](Nilpotent-Primary-Subclasses.md), and [composed SCC class](SCC-Primary-Composition.md). Further progress below q37 is still conditional on the stated hypotheses.

**Norm-aware and degree refinements:** [truncated torsion estimate](Norm-Aware-Truncated-Torsion.md) gives arbitrary-degree local ideal saturation for d=4 through 64 (powers of two) under stated hypotheses. [Richer resultant certificate](Rich-Cyclotomic-Spectral-Charge.md), [bounded-orbit valuation bound](Bounded-Orbit-Threshold.md) and [method positive-gap theorem](Cyclotomic-Method-Gap.md) establish independent arithmetic and methodological refinements.

**Unrestricted q36:** [rank–norm three-resource dual proof](Rank-Norm-Dual-Q36.md) lowers the d=4 all-k sufficient saturation threshold to q≥36 (all dimensions) using the norm-aware inequality, zero-primary KL rank-volume bound and exact interval coverage. No full general conjecture claim.

**Further structural resources:** [valuation residual criterion](Valuation-Residual-Block-Criterion.md) permits some defective local −d blocks under arbitrary triangular coupling; [new cyclotomic trace resource](Cyclotomic-Trace-Resource.md) gives a fourth exact linear inequality for q35. Unrestricted q35 remains open.

**Stronger q35 resources:** [trace bound](Cyclotomic-Trace-Strong.md), [normalized spectral coefficient C<0.897](Q35-Normalized-Spectral.md) and [joint entropy/LP inequalities](Joint-Entropy-LP-Resources.md) improve the necessary constraints; no full q35 proof yet.

**Composed resultant trace:** [stronger resource and its method-specific ceiling](Composed-Resultant-Trace.md) improves the coefficient to 261/400; q35 remains open.

**Exceptional-orbit compensation:** [adjusted trace resource](Exceptional-Orbit-Trace.md) isolates the near-extremal factor and uses its actual low valuation, yielding effective coefficient .665 for the q35 LP, not a universal trace inequality.

**Higher-power torsion:** [arbitrary powers of the nilpotent-primary cokernel](Higher-Power-Norm-Entropy.md) provide new rank-j arithmetic and entropy resources. [Bounded nilpotency saturation](Bounded-Nilpotency-Saturation.md) gives exact d4 subclass costs and projection equality at q≥28+2(j−1). [Unrestricted d8 q203 proof](D8-Q203-Higher-Power.md) exhausts 38,259 exact parameter nodes with zero unresolved; no unrestricted q202 or q35 claim.

**Rank-sensitive filtered transfer:** [d8 q202](D8-Q202-Higher-Power.md) and [d16 q1050](D16-Q1050-Higher-Power.md) lower both unrestricted thresholds, using a scalar derivative argument eliminating the filtered rank loss and stronger entropy tangents. [d8 normalized spectral coefficient](D8-Q202-Normalized-Auxiliary.md) has its own fully exact checker. [Multi-power joint entropy](Multi-Power-Joint-Entropy.md) is an independently reviewed general inequality, not a new d4 threshold.

**Unrestricted d16 q1049:** [new exact certificate](D16-Q1049-Higher-Power.md) combines the [optimized d16 spectral bound](D16-Q1047-Normalized-Auxiliary.md), composed trace resource and exact Fourier–Motzkin elimination: 120,073 nodes, zero unresolved. The q1048/q1047 capped runs are incomplete, not proofs.

**Universal analytic plateau:** [adjacent-power entropy proof](Universal-Adjacent-Power-Saturation.md) gives q≥jb+ceil(d² log₂(d+1)) for every d≥4; [independent Mirsky proof](Universal-Mirsky-Saturation.md) gives q≥bd²+4d. Both are dimension/codimension independent and yield O(d) additive overhead; no interval search or finite-optimality claim.

**Sublinear additive gap:** [discriminant trace and wider adjacent-power rank theorem](Universal-Sublinear-Precision-Gap.md) gives for b≥300 a uniform sufficient threshold bd²+O(d^(7/8)b^(-1/8)+b²). [Quotient-chain entropy](Quotient-Chain-Nil-Entropy.md) rigorously charges all j power factors, improving the earlier single-factor rank bound. Independent written audits, no computational parameter search or exact finite cutoff claim.

**Fixed-point trace saving:** [further analytic refinement](Universal-Fixed-Point-Power-Saving.md) improves the additive overhead to O(d^(6/7)b^(-1/7)+b²) for b≥300 through a bound on the actual trace that closes by a strict algebraic self-consistency inequality. Independently audited written proof, no ideal finite cutoff claim.

**Unrestricted quarter-grid q35:** [complete joint quotient-chain entropy and exact LP proof](Rank-Entropy-FM-Q35.md) gives exact 16k for all n≥k and all q≥35 with projection equality. Native whole-domain result 591,711 nodes, 295,855 splits, zero unresolved; independent exact frontier forest replay agrees with every count. Earlier q35-open notes record historical stages. q34 and the ideal cutoff were open at that stage.

**New q34 necessary resources:** [all-root and even-root norm-rank tangents](Strengthened-Norm-Rank-Tangents.md), [joint spectral and trace charge](Joint-Spectral-Trace-Resource.md) (7,239 exact nodes, zero unresolved), and [nested rank-three mixed entropy](Nested-Rank3-Mixed-Entropy.md). These are independently audited inequalities, not a q34 threshold proof. A derivative-free proof is appended to the [Mirsky weighted positive-part bound](Universal-Mirsky-Saturation.md#derivative-free-positive-part-inequality).

**Fixed fourth-drop q34 and interpolation:** [F₄=64 for every n≥4, q≥34](Q34-Fourth-Drop-Saturation.md), 30,682 exact visits and zero unresolved in independent native/V8 replay. [Resource interpolation](Precision-Resource-Interpolation.md) gives F_k≥floor(16(q−2)k/33)+1 for 4≤q<35. [Exact rational relaxation diagnostic](Q34-Rational-Relaxation-Witness.md) and [filtered +1-primary entropy](Filtered-Plus-One-Entropy.md) identify a method limitation and a strict boundary exclusion; not a matrix counterexample or unrestricted q34 closure.

**Historical q33 fourth-drop gap (now closed):** [63≤F₄≤64 for every n≥4](Q33-Fourth-Drop-Near-Saturation.md); exact E=62 forest (42,019 visits, zero unresolved). E=63 was open at that stage and is now [excluded](Q33-Fourth-Drop-Saturation.md). [Filtered +1 angle-volume](Filtered-Plus-One-Angle-Volume.md) and [integer nil-angle discontinuity](Nil-Filter-Angle-Discontinuity.md) give an exact middle-block estimate and a rigorous obstruction to naive whole-filter continuity, not a rank-drop counterexample.

[Robust nil-angle entropy bound](Robust-Nil-Angle-Entropy.md): dimension-independent continuity when both cross-block energy and nil singular AMGM deficit tend to zero; no q34 closure.

**Fixed fourth-drop q33 closed:** [F₄=64 for all n≥4, q≥33](Q33-Fourth-Drop-Saturation.md). Earlier E=62 forest, structural singular-block reductions and final E=63,s=2 exact 16,415-node forest close all cases. [Near-reducing rank continuity](Near-Reducing-Rank-Continuity.md) and [regularized-determinant angle upper](Robust-Nil-Angle-Regularized-Determinant.md) are dimension-independent analytic results only. General q34 was open at that stage.

**Fixed fifth-drop q34:** [F₅=80 for all n≥5,q≥34](Q34-Fifth-Drop-Saturation.md); exact 48-degree Gram table and mathematical reuse of the q34 R47,H3 forest, zero unresolved in that completed forest. [Three-log Gram resource](Three-Log-Gram-Resource.md) and [Poisson-angle improvement](Robust-Nil-Angle-Poisson.md) are independently reviewed general inequalities; no unrestricted q34 closure.

**All-drop q34 under rank bound:** [rank X≤R subclass](Q34-Rank-Bounded-Subclass.md) proves E≥16h for all dimensions and h≥1; includes reducing kernels and arbitrary cross-SCC coupling with every −4 local multiplicity equal to one. Exact native/V8 58,133 visits, zero unresolved; projection equality and subclass interpolation. Not unrestricted q34.

**Fixed sixth-drop q34 and q32 fourth-drop lower bound:** [F₆=96 for n≥6,q≥34](Q34-Sixth-Drop-Saturation.md), final forests 9,539/27,490 visits, zero unresolved. [63≤F₄≤64 at q32, n≥4](Q32-Fourth-Drop-Near-Saturation.md), E=62 exact 16,517 visits, zero unresolved, E=63 open. [Riccati singular-tail angle](Robust-Nil-Angle-Riccati.md) is a general analytic estimate only, not unrestricted q34.

**Arithmetic and angle-method resources:** [two-adic truncated roots and centered resultants](Truncated-Root-Resultant-Resource.md), [unbounded pointwise singular-tail ratio](Pointwise-Singular-Tail-Obstruction.md) and [full nil-entropy coefficient benchmark >15](Full-Nil-Entropy-Coefficient-Benchmark.md). Independently audited written mathematics; real-matrix method obstructions do not contradict integral Yeo or current robust entropy theorems. No new unrestricted q34 claim.

**Fixed seventh-drop q34:** [F₇=112 all n≥7,q≥34](Q34-Seventh-Drop-Saturation.md), local W41/W54 and three high-orbit exact tables, four independent native/V8 forests 59,744 visits, zero unresolved. [Unfiltered nil-column factorization](Unfiltered-Nil-Column-Determinant.md) is an independently reviewed necessary volume estimate, not unrestricted q34.

**All-multiplicity local Gram resource:** [W≥13a+2 without semisimplicity](Local-Gram-Surplus-All-Multiplicity.md); SCC sum W_A≥13a_A+2c and necessary inequality 13a+2c<15s for q34 counterexamples. [Correlated-row integration](Q34-Correlated-Row-Integration.md) gives an independently audited necessary predicate for future exact checker runs, not full coverage.

**Kernel lattice and local structure:** [exact projection discriminant volume and q34 structural conditions](Kernel-Discriminant-Rank-Bridge.md), including J≤2, semisimple local zero without a −4 condition, disjoint singular principal blocks and a global q34 lower bound. No unrestricted proof or new Lean count.

**Kernel discriminant torsion penalty and sparse localization:** [nonorthogonal gluing/skew rank penalty](Kernel-Discriminant-Torsion-Penalty.md) eliminates the old exact relaxed witness (other inputs remain unexcluded); [sparse residual localization](Sparse-Residual-Localization.md) and [explicit bounded-rank integral quotient](Localized-Integral-Quotient.md) give an exact finite-core reduction with one d-power loss in finite high Smith factor counts. No unrestricted q34 proof.

**Enlarged rank-ratio class and exact compression:** [q34 for b1≤1.01](Q34-Rank-Ratio-101.md) closes the eight clipped roots (45,480 visits), with structural s≤H/12 and improved all-order lower bounds. [Exact high 2-primary Smith presentation](Exact-High-Smith-Compression.md) preserves the finite high exponents exactly, and [quadratic localization](Quadratic-Localization-Bound.md) gives K4=220. No unrestricted q34 or new Lean proof.

**General power resources:** [common lattice denominator across powers](Common-Discriminant-Powers.md), [nested second-transfer penalty](Nested-Discriminant-D2.md) and [all-power nested determinant propagation](All-Power-Nested-Discriminant.md). Exact mathematical audits and point diagnostics pass; one old relaxed point eliminated, others still unexcluded. No unrestricted q34 proof.

**Projection residue and stronger shared discriminant:** [J≤4 and fractional row criteria](Projection-Residue-Rank-Classes.md), [doubled first-power affine resource](Common-D1-Affine-Resource.md) and [shared singular-group quotas](Joint-Singular-Discriminant-Quotas.md). Exact tests confirm added prunes and remaining unexcluded parameters; still no unrestricted q34 proof.

**Partial-layer determinant and shared null-column coupling:** [all-rank-gap partial compensation](Common-Discriminant-Partial-Layer.md), [doubled first-power allocation](Doubled-First-Power-Discriminant.md), [η₀ graph-normalized stack](Graph-Normalized-Eta0-Stack.md). Exact diagnostic exclusions and remaining point-specific slack, not domain-wide closure.

**Cross denominator and coherent local box:** [cross-denominator rank bound](Cross-Denominator-Rank-Surplus.md), [exact five-dimensional local-box exclusion](Q34-Coherent-Local-Box.md) and [shared-log diagnostic point](Q34-Shared-Logs-Diagnostic.md). Center and robust-box dual strictly pass; general q34 was open at that stage.

**Angle and coherent feedback:** [projection-angle leverage](Projection-Angle-Leverage.md), [affine angle/cross-energy restrictions](Affine-Projection-Angle-Leverage.md), and [second fixed-point Farkas certificate](Q34-Coherent-Local-Box.md#5-independent-second-fixed-outer-point); ordinary proofs locally tested and independently audited, no unrestricted q34.

**Reduced four-dimensional boxes and total cross rank:** [three continuous boxes](Q34-Reduced-Four-Dimensional-Boxes.md) excluded by static rational Farkas replay; [Gram Schur resultant](Gram-Schur-Resultant-Continuity.md) provides sharper rank continuity, low-missing-Gram-root saturation, Smith and algebraic-defect charges; [total cross-rank discriminant](Total-Cross-Rank-Discriminant.md), [joint nested cancellation](Joint-Nested-Cross-Cancellation.md) and [rank-sensitive overlap](Rank-Sensitive-Projection-Overlap.md) give new independently audited affine resources. No unrestricted q34 result.

**All-drop q34 for effective Gram deficit ≤1:** [complete structural theorem](Q34-Effective-Gram-One-Saturation.md), with six dimension-free residual tuples and 15,887 new exact root boxes, zero unresolved. [Rational active-coupling hull](Active-Cross-Coupling-Hull.md) includes U_E=0 and broader low-hull conditions, regardless of total U rank. Independent written and exact-source review; general q34 was open at that stage.

**Direct active lattice bounds:** [A and integer Gram restrictions at all powers](Direct-Active-Lattice-Volume.md), with determinantal-divisor charges and four exact 4D boxes certified by a simple D1 tangent. [Joint Gram-energy/algebraic-defect resource](Joint-Gram-Energy-Algebraic-Defect.md) gives stronger effective-rank constraints. All are independently audited; no complete q34 domain theorem.

**Reverse active lattice propagation:** [all-power lattice and rank-area bounds](Reverse-Active-Lattice-Propagation.md), plus [active cross-rank entropy and Smith refinement](Active-Cross-Rank-Entropy.md); no dimension cap. [q34 effective Gram deficit ≤2 with unit rank surplus](Q34-Effective-Gram-Two-Unit-Excess.md) is a new complete restricted subclass, with 15,887 initial roots, 16,465 visits and zero unresolved in final two forests. Independent proofs and exact replay; general q34 was open at that stage.

**High-ratio q34:** [complete b1≥1.12 proof](Q34-High-Rank-Ratio.md) with 19,087 exact visits, 9,543 subdivisions, zero unresolved; lower ratio b1≤1.01 already covered. [Rational reverse two-log](Reverse-Rational-Two-Log.md), [half-root-sensitive Gram](Half-Root-Active-Rank-Three-Log.md), [full-Gram Schur resultants](Active-Half-Root-Schur-Resultant.md) are new audited constraints. General q34 was open in 1.01<b1<1.12 at that stage.

**All effective Gram deficit ≤2:** [complete dimension-free q34 class](Q34-Effective-Gram-Two-Saturation.md) removes unit surplus restriction; remaining 107 normalized tuple forests all close, 10,421 roots, 39,679 visits, zero pending. Independent structural/source review and exact replay; general q34 was open at that stage.
