# High-distance code tensor rigidity

This research package contains an unreviewed preprint and reproducible Lean proof sources. It makes no claim of priority.

- [English manuscript](Simultaneous-Cut-Rigidity.md)
- [中文摘要](研究摘要.md)
- [Verification scope](VERIFICATION.md)
- Main proof: five Lean files in source/, independently rebuilt with Lean 4.19.0 and pinned Mathlib. All even orders 2k ≥ 4, any integer radix ≥ 2, finite high-distance support; energy < 3.
- Supplemental proof: three-unit energy < 4, all even orders 2k ≥ 4 and any integer radix ≥ 2, with stricter modulus. The four-site case uses a kernel-checked finite equality-pattern certificate with a symbolic transfer to arbitrary alphabets.
- [Main clean replay log](LEAN-REPLAY.log) and [supplement replay log](SUPPLEMENT-REPLAY.log).
- Exact finite illustrations: verify_examples.py and EXAMPLES.log. These are not a general proof.

For current verification, use the [Lean 4.37.1 migration and replay](lean437/README.md). VERIFICATION.md describes the original historical commands, exact versions and limitations.

- [Matched and intermediate precision: theorem scope, actual counterexamples and structural obstructions](Matched-Precision-Summary.md).

- [Actual prime-power matched overlapping CP savings and packing](Matched-Prime-Power-Overlap.md).
- [Exact intermediate-precision spectrum, formal conditioned-cut method](Intermediate-Precision-Spectrum.md).

- [Single-separating-cut uniform all-moduli spectrum](One-Cut-Uniform-Modulus.md).
- [One-loss optimizer classification and block grouping](One-Loss-Equality-Classification.md).
- [Strict intermediate precision actual CP counterexamples and sharp architecture-level cost](Intermediate-Precision-Fold.md), with [exact replay](../../check_intermediate_fold.py).
- [Higher-order common-layer folding barrier](Higher-Order-Fold-Barrier.md).

- [Fourier completion: exact matched complex CP and border energy F₁=1, F₂=2, and packed exact spectrum](Fourier-Completion-Exact-Matched.md).

- [Weighted ternary fold: exact ordinary and border ranks](Weighted-Ternary-Fold-Border-Rank.md).
- [General rank-energy and fractional projector core](Rank-Energy-and-Fractional-Projector-Core.md).

- [Exact unit-energy single-cut classification and simplified valuation bridge](Unit-Energy-Cut-Classification.md), with [inverse-block](../../lean/OA9ThirdLossKernel.lean) and [safe-coordinate lift](../../lean/OA9ThirdLossSafeProjection.lean) checked under explicit inputs; full tensor and border-rank bridging remains open.
- [Uniform matched third-loss upper bound and four-unit single-cut criterion](Matched-Third-Loss-Upper-and-Four-Unit-Cuts.md): explicit six-product tensor with [Lean-verified ordinary CP witness](lean437/current/FourierThirdWitness.lean), cost d²+2; exact single-cut criterion and border-rank proof remain written.
- [Loop-discounted vertex-cover bound](Signed-Cover-Proof.md): direct signed-support proof.
- [Global ternary third-loss modular obstruction](Ternary-Third-Loss-Modular-Obstruction.md); [direct exact replay wrapper](../../check_oa_cycle9.py) runs both support checkers and the weighted-fold graph; [Lean finite support proof](../../lean/OA9ThirdLossFinite.lean) verifies the exhaustive criterion (not the full rank proof).

- [Exact unmatched precision via CRT and universal contact bounds](Mixed-Precision-CRT-and-Contact-Inequality.md): written ordinary/border results in two coprime classes and genuinely mixed gcd lower bounds, with [exact constructive replay](new-evidence/check_mixed_precision_crt.js). No Lean claim.

- [Partial prime valuation: global third-loss lower bound seven](Partial-Valuation-Third-Loss-Seven.md), including reusable complex border-rank pencil and simultaneous-cut relaxation sharpness. Written proof and two independent exact signed support replays.
- [Exact code-supported residual spectrum](Support-Only-CRT-Spectrum.md), arbitrary precision and rank threshold with fixed support condition; nothing is claimed for off-support errors.

- [All dividing precision exact four and full low-energy classification](All-Dividing-Precision-Exact-Four.md), written with integer pencil certificate.
- [Exact arc parameter lattice](Arc-Parameter-Lattice.md) (written, symbolically checked).
- [Joined matched ordinary cost theorem](lean437/current/OAMatchedFourBridge.lean) and [dividing-precision bridge](lean437/current/OAMixedFourBridge.lean), strictly compiled and kernel-replayed on pinned Lean 4.37.1.
