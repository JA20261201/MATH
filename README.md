English · [简体中文](README.zh-CN.md)

# Arithmetic Tensor Geometry, Tensor Rank with Two Sources of Error, and Finite Graphs

**JA20261201 and GPT** · Independent research · Unreviewed preprints · No claim of priority

This repository develops arithmetic rank rigidity and rank-saving constructions, as well as independent results on directed triangles. Start with the results below; the detailed research history contains the incremental calculations and superseded bounds.

**License:** [MITNC-1.1 (MIT + No Capture)](LICENSE), source-available, not standard MIT. [License scope and upstream notices](LICENSE-SCOPE.md).

**[Research progress](RESEARCH-PROGRESS.md)** · [1 January manuscripts: PDFs and TeX](publications/2027-01-01/README.md) · [Checksums](publications/2027-01-01/SHA256SUMS)

**[31 December manuscript archive](publications/2026-12-31/README.md)** · [Reciprocity and geometric monodromy](publications/2026-12-31/langlands/INDEX.md) · [Tensor manuscripts](publications/2026-12-31/tensors/INDEX.md). The archive includes five submitted manuscripts and working papers. Several papers overlap or make conditional statements. AI generated most of the proofs and text. Submission is not publication or peer review.

## Selected results and their evidence

| Research result | Scope and verification |
| --- | --- |
| [High-distance code tensors: simultaneous-cut rigidity](supplements/oa-cut-rigidity/lean437/README.md) | Exact full-support rank under the stated strict energy and divisibility conditions. Four ordinary complex CP challenge statements are end-to-end Lean verified. [Published v2](https://certxiv.org/abs/certxiv:2612.00184v2) received TCB-0 on Lean 4.37.1, 20/20 listed declarations checked, and an AI assessment of 84/100 (minor revisions); [Hexagon v2](https://hexagonmath.org/2612.07876v2) is public. Neither is human peer review. |
| [Ternary OLS3: exact third rank-loss cost](supplements/oa-cut-rigidity/All-Dividing-Precision-Exact-Four.md) | For integer d,Q≥2, ordinary and border CP third-loss costs are 3 iff d≡±1 mod Q, 4 iff Q divides d, and ≥5 otherwise (written proof and exact certificates). [Joined Lean theorem](supplements/oa-cut-rigidity/lean437/current/OAMatchedFourBridge.lean) proves the ordinary matched optimum four end-to-end; [mixed upper bridge](supplements/oa-cut-rigidity/lean437/current/OAMixedFourBridge.lean) verifies attainment for all Q dividing d and exactness under the stated valuation condition. General mixed lower and border closure are not yet Lean-formalized. |
| [Unscaled rank-saving law](Unscaled-Rank-Saving.md) | Sharp rank-saving construction and optimal scaling within the stated diagonal family, [end-to-end Lean](lean/Unscaled.lean); adaptive-star exclusions remain written, not universal CP limitations. |
| [Universal Mirsky analytic saturation](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md) | Uniform in matrix size, rank loss, and dyadic d≥4; q≥bd²+4d suffices for exact saturation, written proof without interval search. Full theorem not yet Lean-formalized. |
| [Seymour second-neighborhood theorem](lean/CHSeymour.lean) and [directed triangle special cases](CH-Three-Parts.md) | End-to-end Lean for the stated graph theorems, not the unrestricted Caccetta–Häggkvist conjecture. See [formal scope](lean/README.md#directed-triangles). |

The frozen [OA v1 proof package](publications/oa-rigidity-v1/README.md) contains 23 original modules. The v2 hosted replay checks 20 declarations, including the five newly mapped core claims, on frozen commit `271e1a8a7f8d931190f5b4abcc141006fc53227e`. The v1 receipt is separate. [Full verification boundaries](FORMAL-VERIFICATION.md). [Repository v2 preparation archive (not the exact platform edition)](publications/oa-rigidity-v2-draft/README.md).

## New structural results, 28 December

Four independently checked **written** results, not new Lean-certified theorems or claims of priority:

- [Critical permutation-symmetry breaking](supplements/unscaled-rank-saving/Critical-Symmetry-Breaking.md): for diagonal tensors of order at least four, a correction invariant under a mode cycle of length at least three cannot attain the critical height/error scale with a rank loss in that cycle. Order three yields rational cubic and Witt-index obstructions; an explicit rank-two family with only first-two-mode symmetry attains the same budgets at every dyadic precision q≥2.
- [Sharp Smith torsion budget](supplements/yeo-rank-drops/Sharp-Prime-to-d-Torsion.md): for every integer d≥2, a dimension-free all-Smith-factor inequality and complete equality characterization, with [spectral-free transfer](supplements/yeo-rank-drops/Spectral-Free-Transfer.md) and [exact aligned lattice defect](supplements/yeo-rank-drops/Aligned-Cokernel-Lattice-Defect.md).
- [Adaptive-star factorial criterion](supplements/unscaled-rank-saving/Adaptive-Star-Factorial-Criterion.md): for dyadic-unit leaves, precisely the centers whose coefficient divided by (r−1)! is dyadic permit the critical grid in the common-star class. This is not a general CP impossibility claim.
- [Characteristic onset in affine orthogonal arrays](supplements/oa-cut-rigidity/Characteristic-Onset.md): at d=2 and the stated large modulus, optimal residuals below h losses are coordinate deletions (h=p or p²). Noncoordinate equality first occurs at h for slopes of field degree at most two; the higher-degree gap remains open.

**Cycle 23 (recovered OLS3 and mixed-precision release):** [sharp exceptional-modulus energies, all-Q punctured thresholds and signed residual classification](Cycle23-Results.md). A universal four-real-point algebra attains the puncture bounds; exact integer finite certificates and recovered original Lean sources are linked with their scope. Mixed d≡±6 mod16: true rank-six energy≥13 despite joint three-cut energy12 in a precisely classified phase.

**Cycle 22:** [exact matched / mixed OLS3 ranks, Klein residual classes, modular pencil local–global rule, critical field transition and shifted-torsion refutation](Cycle22-Results.md). These are independently checked written or computer-assisted theorems; only explicitly enumerated algebraic subcertificates are Lean checked. No claim of peer review or worldwide priority.

**Cycle 21B:** [rational group kernels, alternating output escape, and primitive singular pencil](Cycle21B-Results.md). Exact high-precision Q8 rank eight; Klein-four unfolding energy 64 and 49,152 labeled extremizers; a dimension-uniform alternating unfolding theorem; and a new primitive six/seven criterion. Written independent proofs, exact computation, and 28 scoped Lean declarations.

**Cycle 21A:** [exact mixed-prime six/seven rank classification](Cycle21A-Results.md). A single integer lift exists across different local chirality regimes exactly under the prime-power tests; failure of a local test excludes all ordinary and border rank-six lifts. Independent written proof, targeted prior-art comparison and 13 scoped Lean declarations.

**Cycle 20:** [exact low-precision transitions and higher-order compatibility](Cycle20-Results.md). The signed ternary congruence class has minimum true rank 4 at Q=1 and 7 for every Q≥2; continuous weighted pencils and good-unit moduli have exact product criteria. A four-slot counterexample separates all triple-dimension tests over every nontrivial modulus. Independent written proofs and scoped Lean certificates.

**Cycle 19:** [six-regrouping separation, binary multiplication obstruction, and four-dimensional torsion theorem](Cycle19-Results.md). The ternary signed swap has exact genuine rank seven versus six for every three-way regrouping (zero lift), with the lower bound valid for all integer lifts at Q≥3. Uniform eventual lift elimination and the torsion theorem through dimension four.

**Cycle 18:** [exact characteristic onsets, global CP tail rigidity and sharp matrix-lattice envelopes](Cycle18-Results.md). New all-degree cut witnesses, actual CP lower bounds at the high-loss endpoint, a sharp filtered Smith envelope and a higher-shift first-nullity certificate; proof coverage is stated explicitly.

**Cycle 17:** [unrestricted shift-two torsion, exact gluing and critical inverse orbits](Cycle17-Results.md) removes the coordinate-kernel assumption at shift two, sharpens the lattice transfer by an exact index, and proves a critical proper-support output criterion. Written theorem boundaries and checked Lean interfaces are distinguished.

**Cycle 16:** [actual Smith/QR and cofactor interfaces](Cycle16-Formalization.md) include the shorter written Schur-column torsion proof and sharper coordinate-kernel bound, plus verified finite cokernel, real-log, thin-QR and critical cofactor bridges. The complete main theorems are not yet kernel-checked.

**Cycle 15:** [matrix transfer and cyclic contraction](Cycle15-Formalization.md) adds a written full-torsion bound with exact equality classification, and kernel-checked matrix assembly, integer modulus curvature and algebraic tensor endpoints. The remaining rank and height interfaces are explicitly distinguished.

**Formalization update:** [Cycle 14 algebraic bridges](Cycle14-Formalization.md) verify permutation-orbit commutation, the exact diagonal-coordinate rigidity and nonzero nilpotent obstruction, and the sharp continuous scalar QR certificate. These are verified subarguments, not end-to-end versions of the structural theorems. The independently audited [two-exponent QR extension](supplements/yeo-rank-drops/Two-Exponent-QR-Transfer.md) strengthens the adjacent criterion with a sharp asymptotic gain within a structured modulus family; its scalar optimization is kernel-checked.

## Explore the three research tracks

| Track | Entry points | Remaining research |
| --- | --- | --- |
| Tensor rank with two errors | [Latin-square model](Latin-Square-Tensor-Rank.md), [equal-precision XOR](XOR-Tensor-Rank-at-Equal-Precision.md), [rank-saving law](Rank-Saving-Law.md), [weighted Walsh](Weighted-Walsh-Interpolation.md), [conics v1.1](Conics-and-Two-Error-Rank-v1.1.pdf), [OLS3](OLS3-Exact-Rank.md), [S₃](S3-Precision-Threshold-16.md), [Pasch trade](Pasch-Trade-Fixed-Power-Two-Error.md), [height tradeoff](XOR-Height-Tradeoff.pdf). | [Tensor-specific mixed valuation lower bound seven](supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md), [CRT contact inequality](supplements/oa-cut-rigidity/Mixed-Precision-CRT-and-Contact-Inequality.md), general mixed spectrum and border formalization. |
| Arithmetic matrix rank drops | [Uniform analytic bound](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md), [q≥34 unrestricted quarter-grid theorem](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md), [sublinear precision gap](supplements/yeo-rank-drops/Universal-Sublinear-Precision-Gap.md). | q33 and q32 remain open; the local interval certificates and conditional Lean modules are supporting evidence rather than end-to-end proofs. |
| Directed triangles | [Seymour formalization](lean/CHSeymour.lean), [three parts](CH-Three-Parts.md), [extra vertices](CH-Three-Extra.md), [unequal and finite](CH-Finite-and-Unequal.md), [finite transfer](supplements/ch96a/Finite.lean). | Unrestricted CH and general three-part case remain open; finite and structured cases carry explicit hypotheses. |

## Verification and research history

- [Claim-to-evidence ledger and research priorities](RESEARCH-ROADMAP.md) · [Full formal scope](FORMAL-VERIFICATION.md) · [Unified replay instructions](LEAN-VERIFICATION.md).
- [Historical research index, including the complete 28 December update](RESEARCH-HISTORY.md) · [Earlier paper proof archive](MATH-Lean-proofs.zip).
- [Current research PR](https://github.com/JA20261201/MATH/pull/1) · [GitHub Actions](https://github.com/JA20261201/MATH/actions/workflows/verify.yml). Verification is commit-specific, not a claim that the current head necessarily passed.

The [root checker](verify_lean.py) currently configures 256 modules and a minimum of 1171 named axiom reports (116 graph modules; 140 other modules). These are inventory counts, not proof coverage or a measure of mathematical significance. All replay tracks target [Lean 4.37.1](lean-toolchain) and pinned Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Separate written, conditional, exact-computation and end-to-end Lean claims throughout.
