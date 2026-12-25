# High-distance code tensor rigidity

This research package contains an unreviewed preprint and reproducible Lean proof sources. It makes no claim of priority.

- [English manuscript](Simultaneous-Cut-Rigidity.md)
- [中文摘要](研究摘要.md)
- [Verification scope](VERIFICATION.md)
- Main proof: five Lean files in source/, independently rebuilt with Lean 4.19.0 and pinned Mathlib. All even orders 2k ≥ 4, any integer radix ≥ 2, finite high-distance support; energy < 3.
- Supplemental proof: three-unit energy < 4, all even orders 2k ≥ 4 and any integer radix ≥ 2, with stricter modulus. The four-site case uses a kernel-checked finite equality-pattern certificate with a symbolic transfer to arbitrary alphabets.
- [Main clean replay log](LEAN-REPLAY.log) and [supplement replay log](SUPPLEMENT-REPLAY.log).
- Exact finite illustrations: verify_examples.py and EXAMPLES.log. These are not a general proof.

See VERIFICATION.md for commands, exact versions and limitations.

- [Matched and intermediate precision: theorem scope, actual counterexamples and structural obstructions](Matched-Precision-Summary.md).

- [Actual prime-power matched overlapping CP savings and packing](Matched-Prime-Power-Overlap.md).
- [Exact intermediate-precision spectrum, formal conditioned-cut method](Intermediate-Precision-Spectrum.md).
