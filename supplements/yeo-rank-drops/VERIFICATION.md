# Verification scope

**Unrestricted d=4, q≥34:** [full theorem](Q34-Unrestricted-Saturation.md). Complete fresh central root: 116,779 visits, 58,389 subdivisions, 58,390 terminals, no pending or failures. Native and independent hosted V8 match all fields, final assertion-bearing source replay matches. Two independent audits validate the new split active-lattice determinant bound, corrected positive-horizon endpoint, exact code diff, compact domain, low-ratio prefix/clipping provenance, union of low/central/high ratio classes and equality proof. This is an unrestricted computer-assisted matrix result, not an additional Lean theorem count. The ideal q32, q33 and full general problem remain open.

[Mixed Smith interpolation](Mixed-Smith-Interpolation-Q33.md) and [nil-energy deficit q33](Q33-Nil-Energy-Deficit.md): independently checked mixed caps and primary exactness, resource simulation and lattice rank-volume/constant inequalities. No added Lean count or unrestricted q33 result. [Gram negative-part](Q33-Gram-Negative-Part.md) and [signed Schur nil-deficit](Q33-Signed-Schur-Nil-Deficit.md) give stronger actual nil-energy constraints; reducing kernels with b1≥609/640 now satisfy q33.

**Reducing-kernel q33 complete:** [all-dimensional saturation theorem](Q33-Reducing-Kernel-Saturation.md) when U=0, without limiting X nonnormality or nilpotency index. Analytic high-ratio exclusion and complete low-ratio exact forest: 699 visits, 349 splits, zero unresolved, independent native/hosted match. General q33 remains open; no added Lean count.

[Positive near-reducing q33](Q33-Near-Reducing-Saturation.md): 877 visits, 438 splits, zero pending; identical exact native/hosted outputs and independent proof/source audit. [Active rational Gram](Active-Rational-Gram-Nil-Deficit.md), [complementary projected rank](Complementary-Active-Cross-Rank.md), [weighted nil-volume](Weighted-Nil-Volume-Propagation-Q33.md), [coordinate chart](Coordinate-Chart-Rank-Defect.md), [active nil energy](Coordinate-Chart-Active-Nil-Energy.md), [all-power pdet](All-Power-X-Pseudodeterminant.md): independently audited ordinary proof resources, no new Lean count or complete q33 domain.

[q33 outer ratios](Q33-Exact-Outer-Ratio-Certificate.md): two independent full exact root replays, 19,453 visits/9,726 splits and 57,885 visits/28,942 splits, zero remaining; native and hosted exact match, source and component proof audit. [Half-resultant scalar](Half-Resultant-Active-Nil-Deficit.md) exact native/hosted replay and [compact domain](Q33-Compact-Outer-Domain.md) exact prechecks. No unrestricted q33 or new Lean count.

**All-power structural and exact interval resources:** [active Gram nil-energy cancellation](All-Power-Active-Gram-Nil-Cancellation.md) eliminates the actual lattice determinant at every active complement level without orthogonal primary spaces; [signed filtered trace tangents](Signed-Filtered-Transfer-Tangent.md) treats both A±I; [stack concavity and coupled two-rank propagation](Coupled-Stack-Concavity-Tangent.md) reduces two exact local replays from 93/61 visits to 7/3. Independent mathematical audits and exact local diagnostic replays pass; these are not a full q33 central certificate or new Lean count.

**q33 nonpositive trace and low second-rank subclasses complete:** [exact theorem](Q33-Nonpositive-Trace-Low-Second-Rank.md) excludes tau≤0 or b2≤.785 in arbitrary dimensions/drop counts, 2,261/463 exact visits with independent matching replays, no pending. With the outer-ratio theorem only .9<b1<1.12, b2>.785, tau>0 remains. [Lower-trace spectral and all-power lattice-log resources](Lower-Trace-Spectral-Resource.md) supply new independently audited necessary constraints. No extra Lean count.

**q33 nine positive-trace outer shells complete:** [exact partition theorem](Q33-Positive-Outer-Shells.md), 31,959 visits with independent matching exact replays, zero pending; only .95<b1<1.08, .9<b2<1.04, .015<η<.1, 0<τ<.2 remains. [Active Gram log-deficit/nonzero spectrum cancellation](Active-Log-Deficit-Nonzero-Spectrum.md) supplies a new all-power nil rank lower, independently audited with exact scalar verification. No new Lean count.

**New ideal-q32 lattice-curvature criterion:** [kernel-layer lattice curvature](Q32-Kernel-Layer-Curvature-Saturation.md) gives a sufficient q32 subclass without Gram-invariant primary spaces, arbitrary dimension and −4 defect, a q33 tolerance and ideal-precision extensions at d=4,8,16,32,64. [Affine log-deficit endpoint](Active-Log-Deficit-Affine-Shift.md), [coupled stack/lattice tangents](Coupled-Stack-Lattice-Tangent.md), and [positive-trace joint nil entropy](Positive-Trace-Nil-Stack-Joint-Entropy.md) are independently audited resources; seven complete local replays improve 1,013→503 visits. No full q33 claim or new Lean count.

**Three further q33 inner shells complete:** [exact proof](Q33-Inner-Shells.md) excludes high b1, low trace and low η, 11,589 visits, independent matching replays and no pending. Only .95<b1<1.07, .9<b2<1.04, .025<η<.1, .03<τ<.2 remains. General q33 still open.

**Exact nil-power Smith loss and checked conditional algebra:** [nil-power Smith loss](Nil-Power-Smith-Loss-Saturation.md) yields an exact truncated-group identity and strictly enlarges the sufficient q32/q33 classes, with exact integer inclusion and limitation witnesses. [Leftover Smith-factor budget](Nil-Group-Leftover-Smith-Budget.md) and [three-rational-resultant log deficit](Log-Deficit-Three-Rational-Resultants.md) supply audited necessary inequalities. New [curvature algebra](../../lean/KernelLayerCurvature.lean) and [Smith loss algebra](../../lean/NilSmithLossAlgebra.lean) add seven conditional Lean theorem objects, compiled and leanchecker replayed under pinned Lean 4.37.1/Mathlib with standard axioms only. This is not formalization of the underlying lattice/finite-group constructions or a complete q33 theorem.

**All-horizon nil-group budget and interval relaxation diagnostic:** [all-horizon tail Smith bound](Nil-Group-All-Horizon-Tail-Budget.md) generalizes the leftover-factor constraint to every power. [Exact box-relaxation witness and coupled entropy bound](Q33-Interval-Witness-Entropy-Affine.md) verifies a rational point in the weakened interval LP, proves its center is infeasible, and excludes the box with the correlated entropy improvement. Neither an actual matrix counterexample nor a general q33 theorem.


Pinned toolchain: Lean 4.34.1, commit 5045d0056413266e57c625dcd7c365b10e377c52; Mathlib Git revision d13f23b723b8a846827a245b89c10fc7d3f11612.

Upstream source and license: [Junho Yeo versioned Zenodo supplement](https://doi.org/10.5281/zenodo.25507291). Archive first-rank-drop-Supplement.zip SHA256 09f4f03832a5a23815c35a592a20976318c2eab8b7230c37b9251b6d47bb20d0. All 154 entries in supplied SHA256SUMS checked. Original code is MIT licensed per upstream README; we do **not** redistribute its source in this archive. This package imports the original project with its pinned dependencies. Original prerequisite declarations were built from sources (not merely cited). See evidence/prior-build.log and prereq-audit.log. Only the relevant modules were rebuilt, not the entire upstream project.

**Bit-level primary profiles and d128 ideal threshold:** [Exact bit-resolved nil torsion](Bit-Resolved-Nil-Torsion.md) strictly improves whole-d truncation on an actual integer q32 criterion witness. [Pointwise matching and polynomial filters](Polynomial-Filters-and-Primary-Profiles.md) control arbitrary rational-primary polynomials, not just nil powers; [integral primary gluing](Primary-Glue-and-Smith-Profile.md) gives a coupling-sensitive exact connecting-map identity and weighted matching bound. [Two-resultant certificate](D128-Two-Resultant-Ideal-Plateau.md) extends ideal q=114688 at d=128 to the specified energy/Gram-invariant and local SCC classes; semisimple zero alone suffices at q=114679. Includes a restricted-class bound for every dyadic d≥128. All 2,800 rational cells verified, plus exact group-profile examples; six [Lean arithmetic lemmas](../../lean/SmithProfileThreshold.lean) independently compiled and kernel-replayed under Lean 4.37.1. Not full group/lattice Lean formalization, not an unrestricted q33 theorem.

**Sharp rank-limited energy and dimensions; actual group formalization:** [Rank-limited perturbation energy](Rank-Limited-Perturbation-Energy.md) proves an all-rank energy screen and the attained price in rank-equals-drop strata. For nonsingular corrected matrices at equality, the exact minimal dimension for H=4l+j high factors is 2H for b=1, 8l+(0,4,6,7)[j] for b=2, and 8l+(0,5,6,7)[j] for b≥3, q>b. The lower proof uses a binary-code Gauss sum and the upper uses quaternion blocks. [Single exceptional eigenline](Single-Exceptional-Eigenline-Energy.md) gives a sharp one-unit energy gap and a localized residual-prefix resource; [rank-one bridges](Rank-One-Bridge-Threshold.md) give a signed coupling criterion, even for singular blocks. [Three-resultant d256 certificate](D256-Three-Resultant-Ideal-Plateau.md) extends the ideal q=524288 to the specified restricted classes (semisimple zero q≥524287), with 60,000 exact cells and a stronger all-large-d restricted estimate. [Actual finite-group formalization](Primary-Group-Formalization.md) compiles and kernel-replays two modules (26 named theorem declarations; nine central axiom reports) constructing the connecting homomorphism and proving its exact adjacent-layer size identity. This formalizes the finite-group part, not the full matrix conjecture; unrestricted q33 remains open.

**Complete near-floor energy for nonsingular rank-equals-drop, and sharp singular equality dimensions:** [Exact near-floor classification](Near-Floor-Energy-Classification.md) proves that for every n≥2H and q>b the nonsingular rank-H minimum is H(2^q−d)² at the equality dimension, and otherwise exceeds it by exactly H mod 4. A two-unit sparse-skew obstruction closes the last residue case; a dimension-aware determinant bound strengthens the all-rank energy screen. [Singular equality dimension](Singular-Equality-Dimension.md) gives the exact minimum n=a+2H (b=1), a+8l+(0,3,5,7)[j] (b=2), or a+8l+(0,4,6,7)[j] (b≥3), for a≥1, H=4l+j, with a kernel-discriminant and dyadic isotropic lift/Hilbert reciprocity obstruction. These are sharp specified classes, not the unrestricted conjecture. 630 nonsingular and 384 singular exact integer constructions checked; [actual single-skew-edge matrix decoupling](../../lean/SingleSkewEdge.lean) compiled and kernel-replayed (five named declarations, two central axiom reports). The entire sparse-skew/reciprocity proof is not Lean-formalized.

**Arbitrary-nullity cofactor saving and longer exact path range:** [Multiple omitted rows](Multiple-Omitted-Rows-Cofactor.md) saves d signed units per independent geometric null direction in a spanning-tree/maximal-minor bound. At d=4,q=33 it excludes h>0,E≤16h whenever h≥8g (g=true nullity), strengthening the older integrated h≥9g diagnostic. It proves the original all-k path lower bound at d=8,q=171 (F_k=57k when n≥58k), and d=32,q=5045 (F_k=1009k when n≥1010k). [Exact sparse path compression](Sparse-Path-Compression.md) reduces the coupled Smith core to at most 4(E−rank A) active paths and gives a charged Smith/cycle resource; its simpler ratio h≥11g is weaker than the integrated tree bound. [Integral entropy and bounded orbits](Integral-Entropy-Bounded-Orbit.md) gives q33 saturation for H=h−a≥4a with retained even-constant irreducibles of degree≤9, without Gram invariance; a=0 was already covered by Yeo. [Deficient-dimension energy gap](Deficient-Dimension-Energy-Gap.md) strengthens the continuous rank-price for nonsingular rank=h=H, H<n<2H. Exact matrix and rational certificate replays pass; [unit-pivot integer elimination](../../lean/UnitPivot.lean) passes Lean compiler and kernel (seven axiom reports). These are not unrestricted q33 or full matrix Lean formalization.

## Verified entry points (all in src/YeoMain.lean)

- RezeYeo.main_integer_lower: actual integral correction model, no nonsingularity or extra geometry premise. For positive b and t=ceil(q/b), cost ≥ k min(t,2d) where d=2^b. Cost is upstream ATG.Support.cost, sum of squared integer residuals.
- RezeYeo.main_real_lower: actual Grid, real matrix rank, integral wrap K and decoded Frobenius error through upstream ATG.model_rank.
- RezeYeo.main_paths_exact: actual attained minimum for t≤2d and n≥k(t+1), via upstream path construction.
- RezeYeo.main_paths_exact_iff: lower-bound attainment iff paths fit, for t≤2d,t<d², including t=2d,d≥4.
- RezeYeo.main_one_bit_exact: b=1,q≥4, any k≤n, the original absolute error minimum equals sqrt(k), by diagonal deletion.
- YeoMatrixBridge.matrix_lower and matrix_equality in src/YeoFinal.lean are the actual integral core and signed-path equality characterization; regular_base removes the remaining explicit geometry premises. No new theorem is stated as a custom axiom.

## Structure and scope
The source order is in order.txt. The mathematical proof is split among Rayleigh inequalities/rigidity, principal deletion, actual component/Smith accounting, unsigned regular block and principal-minor estimates, signed-path contraction and equality cut, abstract induction, actual matrix instantiation, and original real model/attainment. Intermediate conditional modules keep their hypotheses explicit; YeoFinal discharges them before YeoMain exposes the claims above. We do not conflate finite matrix tests with the new arbitrary-dimensional proof.

## Replay from clean source
1. Obtain the versioned upstream supplement from the DOI above, verify its SHA256SUMS, and install its Lean 4.34.1 toolchain. Its lake-manifest.json pins Mathlib to the stated commit.
2. At the upstream project root, prepare pinned cache and prerequisite modules:
   ```bash
   lake exe cache get
   lake build +ATG.Paths.Basic +ATG.Support.Basic +ATG.RankModel +ATG.Smith +ATG.PathRigidity +ATG.DetBound +ATG.Delete
   ```
   The narrower import list in cache-targets.txt may be used instead of the entire Mathlib cache if desired; the verified run used precisely that route.
3. Run `bash replay.sh /path/to/upstream/project` from this bundle directory. The script copies the new Lean source to a fresh temp directory and compiles all listed modules in dependency order with `-DwarningAsError=true`. It does not modify upstream sources. The independent parallel replay implementation in replay_parallel.py uses the same source and options, with three concurrent independent modules maximum. The sequential script also runs KernelReplay.lean after compilation to replay the new declarations in isolation.
4. The compiler output prints the transitive axioms of the exposed declarations. Only [propext, Classical.choice, Quot.sound] are allowed. Do not accept a build with sorryAx, native-code proof assumptions or a custom axiom.

## Independent acceptance result
All 25 required new modules (2,888 source lines) were successfully rebuilt from clean source copies with Lean 4.34.1 under warnings-as-errors; see evidence/CLEAN-REPLAY.log. A separate kernel-replay run of the locally compiled new module set (KernelReplay.lean, adapted from upstream's MIT replay script) checked 219 distinct theorem objects and confirmed 310 total new project declarations in a reference environment containing only upstream/Mathlib imports. No new project axioms were accepted. The actual run ended exit 0; see evidence/KERNEL-REPLAY.log. The separately compiled upstream prerequisite modules are not counted as our 25 new modules.

The complete proof range is not the full Yeo open problem: b≥2,t>2d is beyond this result. The exact value if t<d² and n<k(t+1) still needs study; the strict unattainability statement is not a formula for that value. Prior literature overlaps paths/nonsingular cases; check priority separately before publication. No peer review claim.


## High-precision addendum

The [precision interpolation note](Precision-Interpolation.md) publishes additional written research, not a claim that the full high-precision matrix problem is machine-verified.

- [HighPrecisionStrict.lean](high-precision-lean/HighPrecisionStrict.lean): the original integer lift model, with no extra matrix premise; strict bound for b≥2, q>2bd, k≥1.
- [HighPrecisionScalar.lean](high-precision-lean/HighPrecisionScalar.lean): scalar implication from the explicit tree/Gram/divisibility inequalities, conditional on those inequalities; not their matrix-level derivation.
- [HighPrecisionConstants.lean](high-precision-lean/HighPrecisionConstants.lean): four exact natural-number comparisons and an integer filter for q=25, not the complete exclusion of matrices.

The original upstream prerequisites and all original 25 compiled modules were rebuilt from clean source; these three new modules additionally compiled with warnings-as-errors in the same pinned Lean 4.34.1 environment. [Compile evidence](evidence/HIGH-PRECISION-COMPILE.log). A separate combined kernel replay returned exit 0 for **28 modules, 233 distinct theorem objects, 324 project declarations**. [Replay evidence](evidence/HIGH-PRECISION-KERNEL-REPLAY.log). Only standard axioms appear. The [extended replay script](high-precision-lean/replay.sh) uses the exact same upstream project and recompiles the full module list before kernel replay. This new script packages the commands used; the actual independent compile used the listed parallel levels for the first 25 and compiled each of the remaining three directly, with the separately run combined replay.

The main high-precision saturation, interpolation matrix inequalities, and normal/real-spectrum subclass proofs remain written proofs beyond the explicitly checked statements. Default 4.37.1 repository CI does not cover this separately pinned supplement.


## Three-drop refinement

[Three-Drop-Refinement.md](Three-Drop-Refinement.md) proves the path lower through q=28 and plateau q≥35 for d=4,k=3, with q=29,…,34 not fully resolved. The proof is independently reviewed mathematics rather than a complete matrix Lean proof. Additional explicit machine checks:

- [HighPrecisionFiniteFilter.lean](high-precision-lean/HighPrecisionFiniteFilter.lean) checks the finite integer tuple implication without enumerating actual matrices.
- [TorsionScalar.lean](high-precision-lean/TorsionScalar.lean) proves the scalar logarithmic coefficient used in the torsion-transfer proof for real d,z,j in the required ranges; it does not prove the underlying torsion-group or matrix steps.

Both new modules compiled under the pinned Lean 4.34.1 with warnings-as-errors ([compile log](evidence/FURTHER-PRECISION-COMPILE.log)). A combined separate kernel replay of the original 25 and all five new modules returned exit 0: **30 modules, 243 distinct theorem objects, 334 project declarations**, only standard axioms ([log](evidence/FURTHER-PRECISION-KERNEL-REPLAY.log)). The updated [extended replay script](high-precision-lean/replay.sh) includes all 30 in dependency order. The separate [exact finite arithmetic diagnostics](evidence/three_drop_refinement.py) certify the scalar constants and enumerated integer filter, not completeness of any matrix search.


## Terminal-chain obstruction

The [terminal-chain note](Terminal-Chain-Obstruction.md) proves d=4,k=3 saturation from q≥33 in writing, not a general Lean proof. [TerminalScalar.lean](high-precision-lean/TerminalScalar.lean) proves the finite-range exact norm-threshold comparison for r≤17 (conditional on the derived norm bound) and the integer deficit equality used when a terminal coordinate is removed. It compiled with warnings-as-errors ([log](evidence/TERMINAL-SCALAR-COMPILE.log)). An independent combined replay returned exit 0 on **31 modules, 248 distinct theorem objects, 339 project declarations** ([kernel log](evidence/TERMINAL-SCALAR-KERNEL-REPLAY.log)). The [extended replay command](high-precision-lean/replay.sh) includes this module. The rank-one torsion-transfer, nilpotent layer norms and deletion iteration are reviewed written arguments and not covered by the scalar verification alone.

[The two-kernel exclusion](Two-Kernel-Exclusion.md) adds a reviewed written matrix proof and [exact rational scalar diagnostics](evidence/two_kernel_checks.py), without changing the 31-module Lean scope.

[The one-kernel trace obstruction](One-Kernel-Trace-Obstruction.md) adds an independently reviewed written proof and [exact integer row-envelope and rational Gram checks](evidence/one_kernel_trace.py), without changing the 31-module Lean scope. The finite checks enumerate only scalar envelopes, not the original matrices.


## Q31 closure

[Complete d=4,k=3 lower bound](Q31-Closure.md) is the independently audited written closure of the final precision q=31. It is not a matrix-level Lean certificate. [Exact scalar arithmetic](evidence/q31_arithmetic.py) and [independent signed row-envelope certificate](evidence/q31_pf_certificate.py) reproduce the finite comparisons and the 86,652 row-multiset screen. The latter leaves just two trace-nonnegative envelope patterns, excluded in the written proof by strong connectivity.

[Q31Arithmetic.lean](high-precision-lean/Q31Arithmetic.lean) proves four exact integer comparison lemmas used in the written argument; these are not the determinant, Gram, or signed-envelope arguments themselves. Warnings-as-errors compile [log](evidence/Q31-ARITHMETIC-COMPILE.log), separate combined kernel replay [log](evidence/Q31-KERNEL-REPLAY.log): **32 modules, 252 distinct theorem objects, 343 project declarations**, exit 0. The [extended replay](high-precision-lean/replay.sh) recreates this separately pinned Lean 4.34.1 build.

Status: the special b=2,k=3 lower-bound question has a complete written proof with matching high-precision upper construction. The unrestricted b,k general problem is not solved; neither is the exact minimum where low-precision paths do not fit. The whole new written argument is not yet end-to-end machine-verified.


### General polynomial transfer kernel, now machine-checked

[TorsionKernel.lean](high-precision-lean/TorsionKernel.lean) proves for arbitrary integer square matrix A, integer d and integer polynomial p that p(A)−p(−d)I factors on the left by A+dI, and p(A) commutes with the correction matrix. It further proves the actual integer-vector implication: if p(A)z=(A+dI)p(A)w, there exists an explicit integral vector t with p(−d)z=(A+dI)t. These are matrix-level lemmas used in the written torsion argument (not merely scalar comparisons). The finite-group order and spectral estimates of the complete argument are not automatically formalized by this module.

[Compile evidence](evidence/TORSION-KERNEL-COMPILE.log); [final combined kernel replay](evidence/Q31-FINAL-KERNEL-REPLAY.log): **33 modules, 256 distinct theorem objects, 348 declarations**, exit 0. Updated [extended replay command](high-precision-lean/replay.sh) includes both Q31Arithmetic and TorsionKernel. Only the usual standard axioms. The complete quarter-grid three-drop theorem remains independently checked written mathematics, not an end-to-end Lean theorem.


## General structural extension

[Uniform-Saturation-and-Structure.md](Uniform-Saturation-and-Structure.md) gives the independently reviewed general all-k saturation improvements (including q≥39 on d=4), a cumulative-tail bound conditionally on singular SCC blocks, projection-energy removal, and the exclusion theorem for one-ended forest attachments. [Exact constants](evidence/adaptive_scalar.py) reproduce the adaptive numerical thresholds and two-logarithm estimates. The written matrix/group arguments are not end-to-end Lean proofs.

[ProjectionRemoval.lean](high-precision-lean/ProjectionRemoval.lean) proves the actual integer-matrix squared-energy identity and projection trace identity from the explicit symmetric scaled projection and eigen-equation hypotheses. [Compilation](evidence/PROJECTION-REMOVAL-COMPILE.log) passes with warnings-as-errors, and [combined kernel replay](evidence/GENERAL-STRUCTURE-KERNEL-REPLAY.log) returns exit 0, **34 modules, 260 distinct theorem objects, 353 declarations**. Only standard axioms. [Extended replay](high-precision-lean/replay.sh) includes it. The real projection rank, rank-perturbation and induction claims are written parts, and no false exact rank subtraction is assumed.

## Stacked-volume threshold

[Stacked-volume threshold](Stacked-Volume-Threshold.md) proves unrestricted d=4 all-k saturation for q≥38 by an independently reviewed written argument. [Exact rational comparisons](evidence/stacked-volume-constants.py) pass. [TransposeTorsion.lean](high-precision-lean/TransposeTorsion.lean) proves four actual integer-matrix implications with no commutativity assumption on the transpose. [Compilation](evidence/TRANSPOSE-TORSION-COMPILE.log) passes under warnings-as-errors with only standard axioms; [combined kernel replay](evidence/TRANSPOSE-TORSION-KERNEL-REPLAY.log) returns exit 0: **35 modules, 266 distinct theorem objects, 359 declarations**. [Extended replay](high-precision-lean/replay.sh) includes the new module. The stacked determinant and finite-group order arguments remain written, not end-to-end Lean formalized.

## Higher-base stacked-volume thresholds

[General refinement](General-Stacked-Thresholds.md) derives the two higher-base thresholds in independently reviewed written proofs. [Exact rational certificates](evidence/general-stack-constants.py) pass. The earlier 35-module Lean replay count is unchanged; neither higher-base volume argument is claimed formalized.

## Filtered stacked-volume refinement

[Filtered refinement](Filtered-Stacked-Thresholds.md) derives the improved thresholds in independently reviewed written proofs; [exact rational certificate](evidence/refined-stack-constants.py) passes. [StackedVolume.lean](high-precision-lean/StackedVolume.lean) proves the actual scalar inequality used in the determinant estimate; [compilation](evidence/STACKED-VOLUME-COMPILE.log) passes warnings-as-errors with only standard axioms. [Combined kernel replay](evidence/STACKED-VOLUME-KERNEL-REPLAY.log) returns exit 0: **36 modules, 267 distinct theorem objects, 360 declarations**. Included in [extended replay](high-precision-lean/replay.sh). The group-order, matrix determinant and trace estimates are not yet end-to-end formalized.

## Joint two-multiplier interval certificate

[Joint-volume proof](Joint-Volume-Interval-Certificate.md) gives a dimension- and codimension-uniform d=4,q≥37 saturation bound using written analytic reductions, two independent mathematical and arithmetic audits, and a [standalone exact BigInt checker](evidence/q37-interval-certificate.js) with integer outward rounding and explicit rational series tails. Run with Node; [independent replay log](evidence/q37-interval-certificate.log) confirms 137,003 nodes, 68,501 splits, 68,502 pruned terminal boxes, zero unresolved. The compact-domain prechecks are included. The pinned Lean count remains 36 modules and 267 distinct theorem objects; interval coverage and full matrix argument are not claimed Lean-verified.

## Arithmetic subclass and discrete reductions

[Semisimple-zero proof](Semisimple-Zero-and-Q36-Obstacle.md) and [discrete reductions](Discrete-Structural-Reduction.md) have independently reviewed written proofs. The [q36 relaxation and threshold certificate](evidence/q36-witness-semisimple-certificate.py) and [exact local Smith obstruction](evidence/rounded-tail-obstruction.py) pass; corresponding replay logs are included. The published general q≥37 threshold is unchanged. These are not end-to-end Lean proofs, so the separate 36-module/267-theorem count is unchanged.

## Resultant and primary-subspace refinements

[Cyclotomic spectral charge](Cyclotomic-Spectral-Charge.md) has an [exact BigInt interval checker](evidence/q34-cyclotomic-certificate.js), independent mathematical/arithmetic audits, and [native replay log](evidence/q34-cyclotomic-certificate.log) showing 23,417 nodes, 11,709 pruned terminal boxes, zero unresolved. [Nilpotent subclasses](Nilpotent-Primary-Subclasses.md) and [SCC composition](SCC-Primary-Composition.md) are independently reviewed written proofs. No unrestricted q34 claim.

[BernoulliKL.lean](high-precision-lean/BernoulliKL.lean) verifies the ratio identity, nonnegativity and two ordered-interval monotonicity bounds for the scalar KL function. [Separate pinned compilation evidence](evidence/BERNOULLI-KL-COMPILE.log): exact source SHA, two successful standalone compilations, only standard axioms. From the pinned upstream project with Mathlib cache available, run `lake env lean -DwarningAsError=true /path/to/BernoulliKL.lean`. Combined replay including this additional module was interrupted by environment loss; no combined count increment. The prior independent 36-module and 267-theorem-object count remains valid.

## Norm-aware valuation and ideal primary/SCC classes

[Norm-aware truncated torsion](Norm-Aware-Truncated-Torsion.md) is an independently reviewed written proof; [exact rational constants](evidence/norm-aware-torsion-constants.py) pass. It proves ideal q≥bd² under stated zero-primary Gram-invariance or corresponding local SCC conditions for d=4,8,16,32,64, without an orbit degree restriction; not an unrestricted bound. [Richer cyclotomic certificate](evidence/q33-cyclotomic-certificate.js) for [q33 coefficient](Rich-Cyclotomic-Spectral-Charge.md) was independently reviewed and [native replay](evidence/q33-cyclotomic-certificate.log) passed (14,909 nodes, 7,455 terminal prunes, zero unresolved). [Bounded-orbit arithmetic](Bounded-Orbit-Threshold.md) includes [exact comparisons](evidence/bounded-orbit-constants.py); [method-gap proof](Cyclotomic-Method-Gap.md) is a written limitation of the specified auxiliary method only. Combined Lean replay remains 36 modules, 267 theorem objects with separate KL compilation.

## Rank–norm dual q36 theorem

[Complete written reduction](Rank-Norm-Dual-Q36.md) establishes d=4,q≥36 all-k saturation, independently audited by two reviewers. [Exact BigInt checker](evidence/q36-third-dual-certificate.js) and [native replay](evidence/q36-third-dual-certificate.log) cover 432,501 nodes (216,250 splits, 216,251 terminal prunes, zero unresolved); all compact-domain and outward-arithmetic checks are included. An additional independent V8 replay of the exact published q36 script also matched all 432,501 nodes, 216,250 splits and 216,251 terminal prunes, zero unresolved (172 seconds). Reproduce from repository root: `node supplements/yeo-rank-drops/evidence/q36-third-dual-certificate.js`. Default GitHub CI does not execute this script. Prior weaker two-resource candidate hit its cap and is not a proof. This result is computer-assisted, not end-to-end Lean. The independent combined Lean replay remains 36 modules / 267 distinct theorem objects plus separate KL compilation.

## Additional local criterion and trace inequality

[Valuation residual criterion](Valuation-Residual-Block-Criterion.md) and [cyclotomic trace resource](Cyclotomic-Trace-Resource.md) are independently reviewed written arguments; the [exact defective-primary matrix witness](evidence/residual-block-witness.py) and [exact rational trace comparisons](evidence/trace-dual-constants.py) pass. These new results are limited to their stated hypotheses and resource inequality, not a complete unrestricted q35 proof. No extra Lean count.

## Stronger trace and joint entropy resources

[Stronger trace](Cyclotomic-Trace-Strong.md) is a written auxiliary proof with [exact rational comparisons](evidence/trace-strong-constants.py). [Normalized spectral coefficient](Q35-Normalized-Spectral.md) was independently audited and [exactly replayed](evidence/q35-normalized-auxiliary.log) over 9,565 nodes (4,783 terminals, zero unresolved), [source](evidence/q35-normalized-auxiliary.js). [Joint entropy and LP elimination](Joint-Entropy-LP-Resources.md) is an independently reviewed written necessary-constraint method; no completed outer q35 coverage is claimed. 36-module / 267-theorem combined Lean count unchanged.

## Composed resultant trace comparison

[Composed trace proof](Composed-Resultant-Trace.md), with independently audited resultant identity, elementary tails and exact [standalone checker](evidence/composed-trace-certificate.js). [Native replay](evidence/composed-trace-certificate.log) passed 70,797 nodes and 35,399 terminal prunes, zero unresolved. The example g(t)=t²−2t+2 bounds the possible universal trace coefficient; it is not a rank conjecture counterexample. No q35 or additional Lean claim.

## Exceptional-orbit trace compensation

[Exceptional-orbit proof](Exceptional-Orbit-Trace.md) combines a scalar bound away from the exceptional factor and a rigorously reviewed variable change. [Standalone exact checker](evidence/exceptional-trace-certificate.js) and [native replay](evidence/exceptional-trace-certificate.log) pass 112,569 nodes, 56,285 terminal boxes, zero unresolved. Both independent analytic and arithmetic audit pass. No complete q35 coverage or additional Lean theorem count is claimed.

## Higher-power torsion and d8 q203

[Higher-power arithmetic and entropy](Higher-Power-Norm-Entropy.md) and [bounded nilpotency subclass](Bounded-Nilpotency-Saturation.md) are independently reviewed written proofs. The latter reuses the exact [normalized spectral certificate](Q35-Normalized-Spectral.md), with the strict rational threshold comparison stated in the proof. [Unrestricted d8 q203](D8-Q203-Higher-Power.md) combines the j=3 group and volume resources and a full-domain BigInt interval certificate. From repository root run `node supplements/yeo-rank-drops/evidence/d8-q203-higher-power-certificate.js`; [native Node v24.24.0 replay](evidence/d8-q203-higher-power-certificate.log) and independent V8 run both give 38,259 nodes, 19,130 terminal boxes, zero unresolved. Exact source SHA256 bd0de1b7cc7120d9b9ca290959c68216bdaa196011fbc4e15983ed6b6c4c7f. Independent mathematical and code audit passed. No end-to-end Lean proof or extra combined theorem objects counted; d8 q202 and d4 q35 remain open.

## Rank-sensitive filtered transfer and multi-power entropy

[Exact filtered loss elimination](Higher-Power-Norm-Entropy.md#exact-removal-of-the-filtered-rank-loss-variable) and [joint multi-power entropy](Multi-Power-Joint-Entropy.md) are independently reviewed written arguments. [d8 normalized spectral coefficient](D8-Q202-Normalized-Auxiliary.md): exact [source](evidence/d8-q202-normalized-auxiliary.js) and [native replay](evidence/d8-q202-normalized-auxiliary.log), 13,189 nodes, 6,595 terminals, no unresolved, identical independent V8 count. [d8 q202](D8-Q202-Higher-Power.md): [source](evidence/d8-q202-higher-power-certificate.js) and [native replay](evidence/d8-q202-higher-power-certificate.log), 109,817 nodes, 54,909 terminals, zero unresolved. [d16 q1050](D16-Q1050-Higher-Power.md): [source](evidence/d16-q1050-higher-power-certificate.js) and [native replay](evidence/d16-q1050-higher-power-certificate.log), 89,051 nodes, 44,526 terminals, zero unresolved. Reproduce by running Node on each linked JS file from the repository root; native Node v24.24.0 results match independent V8 executions. Audited exact BigInt certificates and mathematical reductions, not complete Lean proofs. No new combined Lean theorem count.

## d16 q1049 exact Fourier–Motzkin refinement

[Optimized d16 spectral coefficient](D16-Q1047-Normalized-Auxiliary.md): exact [source](evidence/d16-q1047-normalized-auxiliary.js) and [native replay](evidence/d16-q1047-normalized-auxiliary.log), 15,491 nodes, 7,746 terminal boxes, zero unresolved. [d16 q1049 unrestricted proof](D16-Q1049-Higher-Power.md): exact [source](evidence/d16-q1049-higher-power-certificate.js) and [native replay](evidence/d16-q1049-higher-power-certificate.log), 120,073 nodes, 60,037 terminal boxes, zero unresolved. Separate V8 and native Node v24.24.0 replay match; the q′=1037 normalized coefficient is checked inside matrix source. Run Node on the linked JS files. Independent arithmetic, envelope, Fourier–Motzkin and mathematical reduction audit passed. No claim for q1048 or q1047; no complete Lean verification or new combined theorem objects.

## Universal analytic plateau (all powers of two d≥4)

[Adjacent-power entropy](Universal-Adjacent-Power-Saturation.md) and [independent Mirsky perturbation](Universal-Mirsky-Saturation.md) each give an independently reviewed self-contained written proof of unrestricted high-precision saturation for arbitrary d, n and k in their stated ranges. The former uses joint volume losses and a finite set of exact rational comparisons for the small bases; [standard-library Python source](evidence/universal-adjacent-power-constants.py) and [native log](evidence/universal-adjacent-power-constants.log) reproduce the comparisons and examples. The latter proves q≥bd²+4d by analytic inequalities, including a self-contained derivation of the singular-value perturbation inequality. Neither relies on a numerical parameter search or proves the ideal cutoff bd². No end-to-end Lean verification or new combined theorem objects.

## Sublinear precision overhead and quotient-chain entropy

[Every-power quotient-chain entropy](Quotient-Chain-Nil-Entropy.md) independently audited: Euclidean quotient ranks, determinant factorization and nil-primary energy bounds, KL/Pinsker and variational inequality, with replacement rather than double counting of the previous single-factor bound. [Universal sublinear additive gap](Universal-Sublinear-Precision-Gap.md) independently audited in both the original o(d) and stronger wide-bracket polynomial-saving variants. Analytic discriminant trace estimate, exact inequalities throughout, explicit b≥300. No interval search or new finite threshold claim; no end-to-end Lean verification or added combined theorem objects.

## Fixed-point trace saving

[Fixed-point refinement](Universal-Fixed-Point-Power-Saving.md), independent mathematical audit passed for all wide-bracket rank, trace-dependent stack, epsilon bounds, quotient-chain and discriminant constants, and fixed-point inequalities. The strict integer comparisons 3·26^8<2·64^7 and 168²<144·200 were also evaluated exactly. Gives O(d^(6/7)b^(-1/7)+b²) additive precision overhead for b≥300, not a finite optimality or complete Lean claim.

## Complete unrestricted q35 certificate

[Full written proof](Rank-Entropy-FM-Q35.md), independent mathematical review of transfer, compact-domain inequalities, both higher-power group resources, exceptional-adjusted trace, joint and quotient-chain entropy, lower envelope and Fourier–Motzkin. [Whole-domain exact source](evidence/q35-quotient-chain-fm-certificate.js) starts at the original single root. Run `node supplements/yeo-rank-drops/evidence/q35-quotient-chain-fm-certificate.js` from repository root. Node v24.24.0 completed from zero, using programmatically serialized checkpoints on interrupted runs only, with final [receipt](evidence/q35-quotient-chain-fm-certificate.log) count591711, splits295855, terminals295856, zero unresolved. Published source SHA256 de2e05016e0ace20db9791a0f075160feafd1337a396d3342d1b18fc0307a5a5 (whitespace normalized only). [Independent exact forest receipts](evidence/q35-trusted-forest-receipt.json): native raw prefix474999/12 pending, checked no strict interior overlap, six V8 replay batches total116712 visits with identical predicates. Exact aggregate matches entire native histogram, count and splits; no missing/overlapping frontier roots beyond inclusive boundaries. Earlier experimental hybrid checkpoint transcriptions excluded. No complete Lean verification and no added combined theorem objects; unrestricted q34 remains unproved.

## Strengthened necessary resources for q34

[Norm-rank tangents](Strengthened-Norm-Rank-Tangents.md) and [nested rank-three entropy](Nested-Rank3-Mixed-Entropy.md) have independent written mathematical review, including exceptional x′ slack, cumulative singular-energy bounds and boundary cases. [Joint spectral-trace](Joint-Spectral-Trace-Resource.md) pointwise bound and correlated row independently audited; [exact JavaScript source](evidence/q34-joint-spectral-trace-certificate.js), [native log](evidence/q34-joint-spectral-trace-certificate.log), V8 and native Node v24.24.0 both pass 7,239 nodes, 3,620 terminals, 3,619 splits, zero unresolved. Source SHA256 cd5401bceb865e4eba7161e7827b8fececa8da5aa8cbcf5785c926268cd3772f. This certifies the scalar inequality only, not complete q34 parameter coverage. The derivative-free [Mirsky scalar proof](Universal-Mirsky-Saturation.md#derivative-free-positive-part-inequality) is independently checked ordinary mathematics. No new combined Lean count; q34 remains open.

## Fourth-drop q34 and interpolation

[Written reduction and exact proof](Q34-Fourth-Drop-Saturation.md), [resource interpolation](Precision-Resource-Interpolation.md): independent mathematical and source review passed. [Checker](evidence/q34-k4-restricted-certificate.js) and [native receipt](evidence/q34-k4-restricted-certificate.log): native Node and independent V8 give 17,420 roots, 30,682 visits, 6,631 splits, 24,051 terminals, zero unresolved. [Relaxation diagnostic](Q34-Rational-Relaxation-Witness.md) has [exact source](evidence/q34-rational-relaxation-witness.js) and [receipt](evidence/q34-rational-relaxation-witness.json): 82 positive interval checks, minimum margin 0.000075. [Filtered +1-primary proof](Filtered-Plus-One-Entropy.md) has independent mathematical review and excludes that particular boundary point under the stronger conditions, not its neighborhood. No new end-to-end Lean claim. General q34 remains open.

## Fourth-drop q33 and angle-volume resources

[Written proof and scope](Q33-Fourth-Drop-Near-Saturation.md); independent arithmetic/source audit, [exact source](evidence/q33-k4-discrete-certificate.js) and [native log](evidence/q33-k4-discrete-certificate.log). E=62: 20,593 roots, 42,019 exact visits, 10,713 splits, zero unresolved, native and independent V8 agreement. The E=63 boxes are unresolved, not feasible matrix witnesses. [Filtered +1 angle-volume](Filtered-Plus-One-Angle-Volume.md) and [nil-filter discontinuity](Nil-Filter-Angle-Discontinuity.md) both passed independent mathematical review; the latter is an integer auxiliary-estimate counterexample, not a rank-drop counterexample. No extra Lean count.

[Robust nil-angle entropy](Robust-Nil-Angle-Entropy.md) independently audited, including constant bounds and KL endpoint conventions. No q34 closure.

## Complete fourth-drop q33

[Written final reductions](Q33-Fourth-Drop-Saturation.md), independent review of connected-component, omitted-row/SCC, integer Gram and Smith-product bounds. [Final source](evidence/q33-k4-R31-final-certificate.js) and [native receipt](evidence/q33-k4-R31-final-certificate.log): roots 6,863; visits 16,415; splits 4,776; zero unresolved; exact hosted V8 and native Node match. Exact high-orbit and trace auxiliary prechecks pass. Combined with prior E=62 certificate and structural exclusions, F₄=64 for all n≥4,q≥33. [Near-reducing rank continuity](Near-Reducing-Rank-Continuity.md) and [regularized determinant bound](Robust-Nil-Angle-Regularized-Determinant.md) independently audited. No new Lean count or unrestricted q34 claim.

Independent original-root q35 V8 replay subsequently completed with [exact receipt](evidence/q35-independent-full-v8-receipt.json): 591,711 visits, 295,855 splits, 295,856 terminals and zero unresolved. All 23 emitted checkpoints passed count, geometry and interior disjointness checks. Matches whole native replay.

## Fixed fifth-drop q34 and general resources

[Complete written reduction](Q34-Fifth-Drop-Saturation.md), [Gram orbit table source](evidence/q34-k5-gram-orbit-table.js) and [native receipt](evidence/q34-k5-gram-orbit-table.log). All 48 degrees accounted for (44 positive-mean strict exclusions, 4 nonpositive means impossible); independent mathematical review passed. The remaining normalized R47,H3 forest is identical in every input to the published q34 fourth-drop source (30,682 exact visits, zero unresolved); it need not be re-run. [Three-log Gram resource](Three-Log-Gram-Resource.md) with [exact source](evidence/three-log-gram-certificate.js) and [native log](evidence/three-log-gram-certificate.log) has three positive scalar margins, independently matching hosted V8. [Poisson-angle refinement](Robust-Nil-Angle-Poisson.md) independently checked written math. No further Lean count; unrestricted q34 remains open.

## q34 rank-bounded complement

[Written proof and subclass interpolation](Q34-Rank-Bounded-Subclass.md); [exact source](evidence/q34-rank-bounded-certificate.js) and [native log](evidence/q34-rank-bounded-certificate.log). Independent review of q changes, safe spectral/trace constants and compact domain passed. Native and V8 whole-domain 58,133 visits, 29,066 splits, 29,067 terminals, zero unresolved. The condition rank X≤R is essential; unrestricted q34 remains unproved. No extra Lean count.

## Sixth drop q34 and fourth drop q32

[Sixth-drop proof](Q34-Sixth-Drop-Saturation.md), [source](evidence/q34-k6-discrete-certificate.js), [native receipt](evidence/q34-k6-discrete-certificate.log). Mathematically audited finite branches R63,H4,r1=64 and R47,H3,r1=49…52, independent V8/native exact forests 3,607/9,136 roots, 9,539/27,490 visits, zero unresolved; r65 Gram table exact. [Fourth-drop q32 proof](Q32-Fourth-Drop-Near-Saturation.md), [structural exact source](evidence/q32-k4-structural-certificate.js) and [receipt](evidence/q32-k4-structural-certificate.log), [E62 exact source](evidence/q32-k4-E62-certificate.js) and [receipt](evidence/q32-k4-E62-certificate.log). Independent math/source review, structural exact comparisons pass; E=62 exact 6,659 roots, 16,517 visits, 4,929 splits, zero unresolved. E=63 remains open. [Riccati angle theorem](Robust-Nil-Angle-Riccati.md) independently audited ordinary mathematics. No added Lean verification.

## Truncated p-adic roots and angle-method obstructions

[Truncated root/resultant proof](Truncated-Root-Resultant-Resource.md) independently audited, including exterior Smith prefix inequality, capped subgroup/quotient counts, ultrametric centered resultant, nonnegative scalar weights and common-root exceptions. [Unscaled singular-tail obstruction](Pointwise-Singular-Tail-Obstruction.md) and [full entropy coefficient benchmark](Full-Nil-Entropy-Coefficient-Benchmark.md) independently audited, including Poisson constants, polynomial approximation, singular value comparison and Cauchy–Hadamard growth. Both are real-matrix auxiliary-method examples, not integer rank-drop counterexamples. No new Lean count or unrestricted q34 proof.

## Seventh drop q34 and nil-column determinant bound

[Written proof](Q34-Seventh-Drop-Saturation.md), [final exact source](evidence/q34-k7-discrete-certificate.js), [native receipt](evidence/q34-k7-discrete-certificate.log). Independent review of local W41/W54, global Smith and exact high-orbit tables, component reductions and narrow rank domains. Four native/V8 forests agree: 12,140; 15,657; 22,829; 9,118 visits, respectively; total 59,744; all zero unresolved. [Unfiltered nil-column determinant](Unfiltered-Nil-Column-Determinant.md) has independent written review, no new threshold or Lean count.

## General algebraic multiplicity and correlated row

[Local all-multiplicity Gram theorem](Local-Gram-Surplus-All-Multiplicity.md), independently audited ordinary proof including defective case, [exact rational check](evidence/local-gram-all-multiplicity-check.py) and [native receipt](evidence/local-gram-all-multiplicity-check.log) pass. [Exact correlated row option](Q34-Correlated-Row-Integration.md) independently audited, including signed coefficient lower endpoints and active-envelope logic. No completed broadened checker run or unrestricted q34 claim; no added Lean count.

[Kernel discriminant rank bridge](Kernel-Discriminant-Rank-Bridge.md): independent mathematical audits of exact covolume, discriminant divisibility, SCC nil rank and disjoint principal blocks; previously replayed q34 restricted certificate reused. No new Lean theorem objects or completed wider fringe.

[Kernel discriminant penalty](Kernel-Discriminant-Torsion-Penalty.md), [sparse residual localization](Sparse-Residual-Localization.md) and [bounded-rank integral quotient](Localized-Integral-Quotient.md) passed independent ordinary proof reviews. Native/V8 [exact point diagnostic](evidence/q34-discriminant-penalty-diagnostic.js) agrees on all five results, former witness pruned and others remain unexcluded. No new Lean theorem count or complete parameter-domain coverage.

[Rank-ratio 1.01 subclass](Q34-Rank-Ratio-101.md) complete segmented exact proof: native 300,000 prefix, native/V8 matched continuation 450,000 pending 15, and eight clipped roots closed in 45,480 visits both native/V8. All geometry/raw initialization/predicate changes independently audited; wider domain unfinished. [Exact high Smith compression](Exact-High-Smith-Compression.md) and [quadratic localization](Quadratic-Localization-Bound.md) independently reviewed ordinary proofs.

[Common powers](Common-Discriminant-Powers.md), [nested D2](Nested-Discriminant-D2.md), [all-power nested propagation](All-Power-Nested-Discriminant.md) independently audited ordinary proofs. Both point diagnostics native/V8 outputs match exactly. No new full parameter coverage or Lean theorem.

[Projection residue](Projection-Residue-Rank-Classes.md), [common D1 affine](Common-D1-Affine-Resource.md), [joint quotas](Joint-Singular-Discriminant-Quotas.md) independently audited. Diagnostic 801 finite points and separate exact rational j3 point match native/V8; no complete domain coverage or Lean.

[Partial-layer shared discriminant](Common-Discriminant-Partial-Layer.md), [doubled-group resource](Doubled-First-Power-Discriminant.md), [graph-normalized stack](Graph-Normalized-Eta0-Stack.md) independently audited; exact diagnostic scripts native/V8 match. No new Lean or complete q34 domain claim.

[Cross denominator and chain limitation](Cross-Denominator-Rank-Surplus.md) independent ordinary proof audit. [Exact local box](Q34-Coherent-Local-Box.md) independent native/V8 center and box exact replay, rational Farkas support signs checked (20 weights, 22 columns). [Shared-log diagnostic](Q34-Shared-Logs-Diagnostic.md) 148 checks native/V8 equal, exact new stack exclusion. No general q34 or added Lean theorem.

[Angle leverage](Projection-Angle-Leverage.md) exact native/V8 point check and ordinary proof; [affine reformulation](Affine-Projection-Angle-Leverage.md) including complement-cross cancellation independently audited. [Second fixed point](Q34-Coherent-Local-Box.md#5-independent-second-fixed-outer-point) 19 rational weights and exact regenerated rows; native/V8 exact fields agree, numerical proposal history not part of proof. No complete new domain coverage or Lean.

[Reduced 4D boxes](Q34-Reduced-Four-Dimensional-Boxes.md): independently audited exact outward rows, static rational multipliers (15/22/17), native and V8 exact receipts match; 2 positive and 23 zero weighted left coordinates in each. [Gram Schur resultant](Gram-Schur-Resultant-Continuity.md), [total cross-rank discriminator](Total-Cross-Rank-Discriminant.md), [joint cancellation](Joint-Nested-Cross-Cancellation.md), and [rank-sensitive overlap](Rank-Sensitive-Projection-Overlap.md) are independently reviewed ordinary proofs. Joint-cancellation exact synthetic diagnostic independently replayed. No unrestricted q34 closure or new Lean theorem count.

[Effective Gram deficit ≤1 q34](Q34-Effective-Gram-One-Saturation.md): independent structural reduction, verified reuse of four earlier normalized domains without s/h assumptions, and final H6 exact replay 7,828 + 8,059 roots/visits, zero splits/pending, native and independent V8 exact counts match. [Active coupling hull](Active-Cross-Coupling-Hull.md) independently audited ordinary proof. All dimensions/drop counts under stated class conditions only; no new Lean count.

[Direct active-lattice volume](Direct-Active-Lattice-Volume.md) independent ordinary-mathematics audit, two exact point diagnostics match native/hosted; four local static box replays (12/12/12/11 rational support rows) independently match all exact fields. [Joint Gram energy/defect](Joint-Gram-Energy-Algebraic-Defect.md) independently reviewed written proof. No full-domain closure or new Lean objects.

[Reverse active-lattice propagation](Reverse-Active-Lattice-Propagation.md) and [active cross-rank entropy](Active-Cross-Rank-Entropy.md): independent written proof audits, including arithmetic divisors and endpoints. [Effective Gram deficit ≤2 and unit rank surplus](Q34-Effective-Gram-Two-Unit-Excess.md): exact native/hosted replay 15,887 roots, 16,465 visits, 289 subdivisions, zero pending; independent structural proof audit. No added Lean count or unrestricted q34 claim.

[High-ratio q34](Q34-High-Rank-Ratio.md): 19,087 visits, 9,543 subdivisions, zero pending, exact native and hosted replay. Source audit corrected zero-step endpoint before release. [Rational reverse two-log](Reverse-Rational-Two-Log.md), [half-root-sensitive Gram](Half-Root-Active-Rank-Three-Log.md), [full-Gram Schur resultants](Active-Half-Root-Schur-Resultant.md): independent ordinary proof audits. No added Lean or general q34 result.

[Effective Gram deficit ≤2 q34](Q34-Effective-Gram-Two-Saturation.md): reviewed structural reduction and exact source; 107 tuple forests, 10,421 roots, 39,679 visits, 14,629 splits, no pending. Native and hosted 107 case outputs exactly identical; no added Lean count.
