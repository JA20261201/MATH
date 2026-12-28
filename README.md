English · [简体中文](README.zh-CN.md)

# Arithmetic Tensor Geometry, Tensor Rank with Two Sources of Error, and Finite Graphs

**JA20261201 and GPT** · Independent research · Unreviewed preprints · No claim of priority

**License:** [MITNC-1.1 (MIT + No Capture)](LICENSE), source-available, not standard MIT. [License scope and upstream notices](LICENSE-SCOPE.md).

[Research roadmap and claim-to-evidence ledger](RESEARCH-ROADMAP.md) · [Canonical Lean replay](LEAN-VERIFICATION.md) · [Detailed verification scope](FORMAL-VERIFICATION.md) · [Complete historical research index](RESEARCH-HISTORY.md) · [Current research PR](https://github.com/JA20261201/MATH/pull/1)

This repository studies arithmetic constraints on low-rank tensor and matrix approximations, and special cases of directed-triangle problems. The goal is reusable mathematical results with a precise and reproducible proof, not a count of lemmas or search runs.

**Published OA manuscript:** [certXiv TCB-0](https://certxiv.org/abs/certxiv:2612.00184v1) and [Hexagon](https://hexagonmath.org/2612.07876v1); [frozen proof package](publications/oa-rigidity-v1/README.md). The certXiv AI assessment recommended major revision. TCB-0 attests to replay of the frozen package; the platform's 15 named declarations are auxiliary lemmas, not five end-to-end manuscript theorems. Neither platform record implies human peer review.

## Simultaneous-cut rigidity of high-distance code tensors

[Four exact-CP challenge statements and solutions](supplements/oa-cut-rigidity/lean437/README.md): strict energy thresholds for full and partial orthogonal arrays under stated divisibility conditions are proved in Lean.

[Matched precision](supplements/oa-cut-rigidity/Fourier-Completion-Exact-Matched.md): written exact first and second rank-loss costs 1 and 2 for ternary OA, with explicit Lean-verified CP constructions. [Third rank-loss obstruction](supplements/oa-cut-rigidity/Ternary-Third-Loss-Modular-Obstruction.md): written global lower bound F₃≥4 under the prime-valuation conditions; [finite witness certificate](lean/OA9ThirdLossFinite.lean) checked in Lean. The ordinary-rank canonical ordered support and witness are now derived in [Lean](supplements/oa-cut-rigidity/lean437/current/CanonicalCover.lean); **End-to-end ordinary CP lower bound now verified for the canonical array:** [no_six_from_grid](supplements/oa-cut-rigidity/lean437/current/CanonicalThirdObstruction.lean), [matched_third_cost and valuation_third_cost](supplements/oa-cut-rigidity/lean437/current/CanonicalMatchedThird.lean). Starting with the original shared integer grid and complex approximation, these prove scaled squared error at least four whenever a six-term CP decomposition exists and either Q=d≥2 or 0<vₚ(d)<2vₚ(Q). No pair-space, graph, inverse or finite witness hypothesis remains. [Both OLS3 conventions and supplied coordinate-symbol relabelings](supplements/oa-cut-rigidity/lean437/current/CanonicalRelabelThird.lean) are also verified; classification of all ternary full arrays up to relabeling and border-rank closure remain written mathematics. Attainment is now settled in the matched model (see the exact theorem below).

**Matched third-loss endpoint SOLVED for ordinary AND border CP (28 December):** [Exact cost four at every matched precision](supplements/oa-cut-rigidity/Matched-Third-Loss-Exact-Four.md) constructs six rational product terms of energy four for every integer d=Q≥2, by specializing a rational border arc at a nonzero parameter preserving the integral grid. Combined with the previous all-error lower bound, F₃^CP(d,d)=F₃^border(d,d)=4. [Lean 4.37.1 upper existence theorem](supplements/oa-cut-rigidity/lean437/current/OA11Universal.lean) proves the all-d normalized six-product rational representation, common integer lift and exact scaled energy; [symbolic replay](supplements/oa-cut-rigidity/new-evidence/check_matched_third_exact_four.js) checks the polynomial identities and explicit instances. The full matched ordinary upper and lower are now joined in a single Lean theorem; border closure remains written. At d=2 the independent [energy-five integer witness](supplements/oa-cut-rigidity/Energy-Five-Six-Integral-Products.md) shows the 2-integral six-product minimum is exactly five, distinct from unrestricted CP.

**Exact arithmetic classification at costs 3 and 4 (28 December):** [all dividing precisions](supplements/oa-cut-rigidity/All-Dividing-Precision-Exact-Four.md): for canonical OLS3, ordinary and border CP third-loss cost is 3 iff d≡±1 mod Q, 4 iff Q divides d, and at least 5 otherwise; partial prime valuation strengthens the bound to 7. The new all-divisor lower is a written proof with independent integral-pencil certificates. [Joined complex Lean theorem](supplements/oa-cut-rigidity/lean437/current/OAMatchedFourBridge.lean) proves the full matched ordinary least cost in a single statement, and [dividing-precision bridge](supplements/oa-cut-rigidity/lean437/current/OAMixedFourBridge.lean) proves all-divisor attainment and exactness under the earlier valuation condition, with fresh strict compile and independent kernel replay. The general lower and border closure are not Lean claims. [Arc parameter lattice](supplements/oa-cut-rigidity/Arc-Parameter-Lattice.md) gives a shorter uniform specialization and exact arc-restricted mixed cost.

**Partial prime valuation: tensor-specific obstruction (28 December).** [Exact lower bound seven](supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md): if some prime has 0<vₚ(d)<vₚ(Q), then ordinary and border rank six require energy ≥7, for *every* shared integral lift. All three balanced cuts can attain energy six when Q divides d², so this separates them from actual CP. A linear rank pencil and two independent exact support/signed-certificate programs prove the stronger written result (not Lean). Additionally [the code-supported residual spectrum](supplements/oa-cut-rigidity/Support-Only-CRT-Spectrum.md) gives a sharp arithmetic formula for every rank threshold and prescribed on-support residual, by CRT and local Smith factors. It is not an unrestricted optimum.

**Unmatched precision (28 December, written proofs):** [CRT and universal contact inequality](supplements/oa-cut-rigidity/Mixed-Precision-CRT-and-Contact-Inequality.md) proves exact ordinary and border costs English · [简体中文](README.zh-CN.md)

# Arithmetic Tensor Geometry, Tensor Rank with Two Sources of Error, and Finite Graphs

**JA20261201 and GPT** · Independent research · Unreviewed preprints · No claim of priority

**License:** [MITNC-1.1 (MIT + No Capture)](LICENSE), source-available, not standard MIT. [License scope and upstream notices](LICENSE-SCOPE.md).

[Research roadmap and claim-to-evidence ledger](RESEARCH-ROADMAP.md) · [Canonical Lean replay](LEAN-VERIFICATION.md) · [Detailed verification scope](FORMAL-VERIFICATION.md) · [Complete historical research index](RESEARCH-HISTORY.md) · [Current research PR](https://github.com/JA20261201/MATH/pull/1)

This repository studies arithmetic constraints on low-rank tensor and matrix approximations, and special cases of directed-triangle problems. The goal is reusable mathematical results with a precise and reproducible proof, not a count of lemmas or search runs.

**Published OA manuscript:** [certXiv TCB-0](https://certxiv.org/abs/certxiv:2612.00184v1) and [Hexagon](https://hexagonmath.org/2612.07876v1); [frozen proof package](publications/oa-rigidity-v1/README.md). The certXiv AI assessment recommended major revision. TCB-0 attests to replay of the frozen package; the platform's 15 named declarations are auxiliary lemmas, not five end-to-end manuscript theorems. Neither platform record implies human peer review.

## Simultaneous-cut rigidity of high-distance code tensors

[Four exact-CP challenge statements and solutions](supplements/oa-cut-rigidity/lean437/README.md): strict energy thresholds for full and partial orthogonal arrays under stated divisibility conditions are proved in Lean.

[Matched precision](supplements/oa-cut-rigidity/Fourier-Completion-Exact-Matched.md): written exact first and second rank-loss costs 1 and 2 for ternary OA, with explicit Lean-verified CP constructions. [Third rank-loss obstruction](supplements/oa-cut-rigidity/Ternary-Third-Loss-Modular-Obstruction.md): written global lower bound F₃≥4 under the prime-valuation conditions; [finite witness certificate](lean/OA9ThirdLossFinite.lean) checked in Lean. The ordinary-rank canonical ordered support and witness are now derived in [Lean](supplements/oa-cut-rigidity/lean437/current/CanonicalCover.lean); **End-to-end ordinary CP lower bound now verified for the canonical array:** [no_six_from_grid](supplements/oa-cut-rigidity/lean437/current/CanonicalThirdObstruction.lean), [matched_third_cost and valuation_third_cost](supplements/oa-cut-rigidity/lean437/current/CanonicalMatchedThird.lean). Starting with the original shared integer grid and complex approximation, these prove scaled squared error at least four whenever a six-term CP decomposition exists and either Q=d≥2 or 0<vₚ(d)<2vₚ(Q). No pair-space, graph, inverse or finite witness hypothesis remains. [Both OLS3 conventions and supplied coordinate-symbol relabelings](supplements/oa-cut-rigidity/lean437/current/CanonicalRelabelThird.lean) are also verified; classification of all ternary full arrays up to relabeling and border-rank closure remain written mathematics. Attainment is now settled in the matched model (see the exact theorem below).

**Matched third-loss endpoint SOLVED for ordinary AND border CP (28 December):** [Exact cost four at every matched precision](supplements/oa-cut-rigidity/Matched-Third-Loss-Exact-Four.md) constructs six rational product terms of energy four for every integer d=Q≥2, by specializing a rational border arc at a nonzero parameter preserving the integral grid. Combined with the previous all-error lower bound, F₃^CP(d,d)=F₃^border(d,d)=4. [Lean 4.37.1 upper existence theorem](supplements/oa-cut-rigidity/lean437/current/OA11Universal.lean) proves the all-d normalized six-product rational representation, common integer lift and exact scaled energy; [symbolic replay](supplements/oa-cut-rigidity/new-evidence/check_matched_third_exact_four.js) checks the polynomial identities and explicit instances. The full matched ordinary upper and lower are now joined in a single Lean theorem; border closure remains written. At d=2 the independent [energy-five integer witness](supplements/oa-cut-rigidity/Energy-Five-Six-Integral-Products.md) shows the 2-integral six-product minimum is exactly five, distinct from unrestricted CP.

**Exact arithmetic classification at costs 3 and 4 (28 December):** [all dividing precisions](supplements/oa-cut-rigidity/All-Dividing-Precision-Exact-Four.md): for canonical OLS3, ordinary and border CP third-loss cost is 3 iff d≡±1 mod Q, 4 iff Q divides d, and at least 5 otherwise; partial prime valuation strengthens the bound to 7. The new all-divisor lower is a written proof with independent integral-pencil certificates. [Joined complex Lean theorem](supplements/oa-cut-rigidity/lean437/current/OAMatchedFourBridge.lean) proves the full matched ordinary least cost in a single statement, and [dividing-precision bridge](supplements/oa-cut-rigidity/lean437/current/OAMixedFourBridge.lean) proves all-divisor attainment and exactness under the earlier valuation condition, with fresh strict compile and independent kernel replay. The general lower and border closure are not Lean claims. [Arc parameter lattice](supplements/oa-cut-rigidity/Arc-Parameter-Lattice.md) gives a shorter uniform specialization and exact arc-restricted mixed cost.

**Partial prime valuation: tensor-specific obstruction (28 December).** [Exact lower bound seven](supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md): if some prime has 0<vₚ(d)<vₚ(Q), then ordinary and border rank six require energy ≥7, for *every* shared integral lift. All three balanced cuts can attain energy six when Q divides d², so this separates them from actual CP. A linear rank pencil and two independent exact support/signed-certificate programs prove the stronger written result (not Lean). Additionally [the code-supported residual spectrum](supplements/oa-cut-rigidity/Support-Only-CRT-Spectrum.md) gives a sharp arithmetic formula for every rank threshold and prescribed on-support residual, by CRT and local Smith factors. It is not an unrestricted optimum.

**Unmatched precision (28 December, written proofs):** [CRT and universal contact inequality](supplements/oa-cut-rigidity/Mixed-Precision-CRT-and-Contact-Inequality.md) proves exact ordinary and border costs F_j=j`$ for coprime d,Q with d≡±1 modulo Q and n≥2j; exact cost 2j for opposite-sign CRT blocks with distinct odd prime witnesses and n≥3j. For genuinely mixed gcd, 1<gcd(d,Q)<Q, every rank-loss-j residual has absolute sum ≥2j, hence energy ≥2j, and ≥2j+1 if a partial prime valuation exists and Q does not divide d². These are all-dimensional written theorems; the [exact CRT checker](supplements/oa-cut-rigidity/new-evidence/check_mixed_precision_crt.js) reproduces explicit integer CP witnesses. Not Lean-formalized and no claim of external priority. The single-cut equality example is not a CP upper.

**Historical shared-lift and CP-specific tests (written / exact computation):** [Shared arithmetic lifts](supplements/oa-cut-rigidity/Shared-Lift-Dual-and-Pair-Space.md) proves a symbolic third-loss earlier lower bound ≥5 (now strengthened to ≥7) when some prime has 0<vₚ(d)<vₚ(Q), establishes a common-lift dual test, and excludes 54 literal matched energy-four fold perturbations at d=2 by exact pair-space dimensions (ordinary and border CP ≥7 for these tensors). The common mod-8 gate is necessary only; all balanced cuts may have rank 6 without CP rank ≤6. The matched optimum is now settled; this older result excludes only its stated family. These additions are not Lean-formalized.

**Unrestricted shared-lift obstruction (written / exact computation):** [Fixed tensor-rank obstruction](supplements/oa-cut-rigidity/Tensor-Lift-Obstruction-Energy-Four.md) and its [standalone replay](supplements/oa-cut-rigidity/new-evidence/check_tensor_lift_obstruction.js) reduce the 42 balanced-cut support orbits to 18 under a common lift, then to six under a CP-sensitive linear map. For matched d=Q=2, sign changes reduce 96 signed representatives to six exact feasibility problems; the same 12 orbit exclusions hold when v₂(d)=v₂(Q)=1. These are necessary obstructions for arbitrary integer B, not proof of feasibility or the global optimum. New results are not Lean-formalized.

**Exact arithmetic rank for energy ≤4 (written / exact computation):** [2-integral six-product exclusion and seven-term construction](supplements/oa-cut-rigidity/Integral-Energy-Four-Exact-Rank.md) proves the minimum number of product summands integral at 2 is exactly seven at matched d=Q=2, allowing arbitrary common integer B. The [standalone checker](supplements/oa-cut-rigidity/new-evidence/check_integral_six_product.js) confirms the exhaustive mod-four exclusion and explicit upper witness. A rational rank-six tensor of format 3⁴ with saturated cuts but no integral-at-2 rank-six decomposition demonstrates the gap to complex CP. The unrestricted optimum is four, attained by rational products with denominators; the earlier restricted lower bound remains exact but is not Lean-formalized.

**Exact single-cut classification (written):** [unit-energy cut theorem and valuation bridge](supplements/oa-cut-rigidity/Unit-Energy-Cut-Classification.md) characterizes when energy j achieves j matrix-rank losses by the dimension and residue of d modulo |Q|, gives explicit matching blocks, and simplifies the pair-space proof. The necessary obstruction transfers to ordinary and border tensor rank; single-cut sufficiency does not. The inverse-block and safe-coordinate lift are now [kernel-replayed Lean bridges](lean/README.md#simultaneous-cut-rigidity); the actual tensor theorem is not yet end-to-end.

**Third-loss upper bound (explicit Lean-verified ordinary CP witness; written border-rank proof):** [six-product Fourier completion and exact four-unit single-cut criterion](supplements/oa-cut-rigidity/Matched-Third-Loss-Upper-and-Four-Unit-Cuts.md) gives 4 ≤ F₃(d,d) ≤ d²+2 for ordinary and border complex CP. This older upper bound is now superseded at matched precision by the exact-four theorem below. A reusable saturated-minor rank bound classifies four-unit residuals on one cut; it is not a simultaneous tensor construction. [Lean existence theorem](supplements/oa-cut-rigidity/lean437/current/FourierThirdWitness.lean) certifies the scaled grid identity, residual energy and CP≤6. [Exact regression checker](supplements/oa-cut-rigidity/new-evidence/check_matched_third_upper.py).

[Full spectrum, high-distance and intermediate-precision results](RESEARCH-HISTORY.md#simultaneous-cut-rigidity-of-high-distance-code-tensors) distinguish end-to-end ordinary CP claims from written extensions.

## Beyond two rank drops in arithmetic matrix approximation

[Unrestricted quarter-grid q≥34 theorem](supplements/yeo-rank-drops/Q34-Unrestricted-Saturation.md) gives F_k=16k for all n≥k in the stated model, a computer-assisted written proof with exact intervals. It is not an end-to-end Lean theorem. [Universal analytic sufficient threshold](supplements/yeo-rank-drops/Universal-Mirsky-Saturation.md) gives q≥bd²+4d for d=2^b≥4. The ideal boundary and general q33 remain open. [Detailed history and partial results](RESEARCH-HISTORY.md#beyond-two-rank-drops-in-arithmetic-matrix-approximation).

## Directed triangles and the Caccetta–Häggkvist conjecture

[Lean index](lean/README.md#directed-triangles) · [Three-part paper](CH-Three-Parts.md) · [Two parts with extra vertices](CH-Three-Extra.md).

### Three parts with arbitrary arcs between them

Proved special cases with vertex-transitive interiors, including unequal orders; the unrestricted three-part case stays open.

### Finite orders without a partition

[Finite transfer and external certificate](supplements/ch96a/Finite.lean) cover all orders through 65 and further stated residue classes. Consult the exact hypotheses and dependency closure.

### Other proved cases

[Detailed results and limits](RESEARCH-HISTORY.md#directed-triangles-and-the-caccettahäggkvist-conjecture). The full conjecture remains open.

## Tensor rank with two sources of error

[Latin-square model](Latin-Square-Tensor-Rank.md) · [Equal-precision XOR](XOR-Tensor-Rank-at-Equal-Precision.md) · [Conics v1.1](Conics-and-Two-Error-Rank-v1.1.pdf). Read the explicit assumptions and [verification scope](FORMAL-VERIFICATION.md).

## Reducing the rank of the original XOR table

[Unscaled diagonal family](Unscaled-Rank-Saving.md) · [Lean theorem](lean/Unscaled.lean). The main theorem is end-to-end for its stated rational diagonal class; the star-architecture exclusions (Theorems 4–5) are written arguments and do not rule out all possible decompositions.

## Why the earlier interpolation formulas require scaling

[Weighted Walsh interpolation](Weighted-Walsh-Interpolation.md) · [Lean lower bound](lean/RankSavingWeighted.lean). The minimum scales refer to the specified formulas, not universal CP limitations.

## The cost of saving one term per block

[Rank-saving law](Rank-Saving-Law.md) · [Formal verification](FORMAL-VERIFICATION.md#rank-saving-law).

## Exact rank for OLS3

[Exact-rank paper](OLS3-Exact-Rank.md) · [Reproduction archive](OLS3-Reproduction.zip) · [Verification scope](FORMAL-VERIFICATION.md#ols3). The reported minimum for binary precision q≥3 is 6; q=1 and 2 remain open between 5 and 6. The upper construction is Lean-checked, and the lower-bound enumeration has remaining non-formalized bridging steps.

## Other research

[S₃](S3-Precision-Threshold-16.md) (rank 6 from the stated sufficient threshold; the minimal threshold and complete lower-bound formalization are open), [height tradeoff](XOR-Height-Tradeoff.pdf), [Pasch trade](Pasch-Trade-Fixed-Power-Two-Error.md). See the [complete index](RESEARCH-HISTORY.md#other-research).

## Versions and archives

The [root checker](verify_lean.py) currently configures 181 modules and a minimum of 676 named axiom reports (116 graph modules; 65 other modules). This is a build inventory only. The canonical toolchain is [Lean 4.37.1](lean-toolchain) with Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`; the [last verified baseline](https://github.com/JA20261201/MATH/actions/runs/51923481770) passed all five jobs at commit `6bff7c105cb2fafe3fbedb6262acfbb17d58a135`. New changes require new verification; see [coverage and commands](LEAN-VERIFICATION.md).

[Early three-paper proof archive](MATH-Lean-proofs.zip) · [Full research history](RESEARCH-HISTORY.md). Historical receipts preserve the original versions.

## Open questions

[Active priorities and evidence requirements](RESEARCH-ROADMAP.md). See [historic open questions](RESEARCH-HISTORY.md#open-questions) for additional directions.

## Early OLS3 notes

[Preserved research notes and checks](RESEARCH-HISTORY.md#early-ols3-notes).
