English · [简体中文](README.zh-CN.md)

# Arithmetic Tensor Geometry, Tensor Rank with Two Sources of Error, and Finite Graphs

**JA20261201 and GPT** · Independent research · Unreviewed preprints · No claim of priority

This repository develops arithmetic rank rigidity and rank-saving constructions, as well as independent results on directed triangles. Start with the results below; the detailed research history contains the incremental calculations and superseded bounds.

**License:** [MITNC-1.1 (MIT + No Capture)](LICENSE), source-available, not standard MIT. [License scope and upstream notices](LICENSE-SCOPE.md).

## Selected results and their evidence

| Research result | Scope and verification |
| --- | --- |
| [High-distance code tensors: simultaneous-cut rigidity](supplements/oa-cut-rigidity/lean437/README.md) | Exact full-support rank under the stated strict energy and divisibility conditions. Four ordinary complex CP challenge statements are end-to-end Lean verified. [Published v1](https://certxiv.org/abs/certxiv:2612.00184v1) received TCB-0 and an AI assessment of 69/100 (major revision); [Hexagon v1](https://hexagonmath.org/2612.07876v1). Neither is human peer review. |
| [Ternary OLS3: exact third rank-loss cost](supplements/oa-cut-rigidity/All-Dividing-Precision-Exact-Four.md) | For integer d,Q≥2, ordinary and border CP third-loss costs are 3 iff d≡±1 mod Q, 4 iff Q divides d, and ≥5 otherwise (written proof and exact certificates). [Joined Lean theorem](supplements/oa-cut-rigidity/lean437/current/OAMatchedFourBridge.lean) proves the ordinary matched optimum four end-to-end; [mixed upper bridge](supplements/oa-cut-rigidity/lean437/current/OAMixedFourBridge.lean) verifies attainment for all Q dividing d and exactness under the stated valuation condition. General mixed lower and border closure are not yet Lean-formalized. |
| [Unscaled rank-saving law](Unscaled-Rank-Saving.md) | Sharp rank-saving construction and optimal scaling within the stated diagonal family, [end-to-end Lean](lean/Unscaled.lean); adaptive-star exclusions remain written, not universal CP limitations. |
| [Universal Mirsky analytic saturation](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md) | Uniform in matrix size, rank loss, and dyadic d≥4; q≥bd²+4d suffices for exact saturation, written proof without interval search. Full theorem not yet Lean-formalized. |
| [Seymour second-neighborhood theorem](lean/CHSeymour.lean) and [directed triangle special cases](CH-Three-Parts.md) | End-to-end Lean for the stated graph theorems, not the unrestricted Caccetta–Häggkvist conjecture. See [formal scope](lean/README.md#directed-triangles). |

The frozen [OA v1 proof package](publications/oa-rigidity-v1/README.md) contains 23 original modules. TCB-0 refers to replay of that package; the platform's 15 named declarations are auxiliary lemmas, not five end-to-end manuscript statements. [Full verification boundaries](FORMAL-VERIFICATION.md). [Revised v2 source and review response (draft, not yet resubmitted)](publications/oa-rigidity-v2-draft/README.md).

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

The [root checker](verify_lean.py) currently configures 181 modules and a minimum of 676 named axiom reports (116 graph modules; 65 other modules). These are inventory counts, not proof coverage or a measure of mathematical significance. All replay tracks target [Lean 4.37.1](lean-toolchain) and pinned Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Separate written, conditional, exact-computation and end-to-end Lean claims throughout.
