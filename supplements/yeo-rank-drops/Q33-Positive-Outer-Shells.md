# q33 positive-trace outer shells: nine complete exact domains

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem.** In the integral quarter-grid rank-drop problem at q≥33, any candidate with E≤16h and h>a (notation of the [q34 unrestricted proof](Q34-Unrestricted-Saturation.md)) must satisfy all of

```math
 .95<b_1<1.08,\qquad .9<b_2<1.04,\qquad .015<\eta<.1,\qquad 0<\tau<.2.
```

No dimension or drop-count bound is imposed. This is a strengthening of the [previous outer ratio](Q33-Exact-Outer-Ratio-Certificate.md) and [nonpositive trace/low second-rank](Q33-Nonpositive-Trace-Low-Second-Rank.md) results, not yet a proof of the unrestricted q33 threshold.

## Exact domain partition

Start with the remaining closed rectangle [.9,1.12]×[.785,1.12]×[0,.26]×[0,1.15] from the previous theorem and the compact prechecks. The coordinate order is b1,b2,eta,tau. The nine fresh closed roots explicitly listed below and in the [standalone checker](evidence/q33-positive-outer-shells-exact.js) are considered in order; endpoints overlap intentionally, and rank order b2≤b1 is a necessary clamp. Subtracting the first four roots leaves [.95,1.08]×[.785,1.08]×[0,.13]×[0,.265], since b2≤b1. Subtracting the next five leaves the stated smaller open region; no unverified central prefix is used.

| Root | b1 | b2 | eta | tau | Visits | Splits |
|---|---|---|---|---|---:|---:|
| high-tau | [0.9,1.12] | [0.785,1.12] | [0,0.26] | [0.265,1.15] | 4,199 | 2,099 |
| high-eta | [0.9,1.12] | [0.785,1.12] | [0.13,0.26] | [0,0.265] | 1,401 | 700 |
| high-b1 | [1.08,1.12] | [0.785,1.12] | [0,0.13] | [0,0.265] | 3,783 | 1,891 |
| low-b1 | [0.9,0.95] | [0.785,0.95] | [0,0.13] | [0,0.265] | 2,557 | 1,278 |
| low-b2 | [0.95,1.08] | [0.785,0.9] | [0,0.13] | [0,0.265] | 6,385 | 3,192 |
| high-b2 | [0.95,1.08] | [1.04,1.08] | [0,0.13] | [0,0.265] | 179 | 89 |
| tau20 | [0.95,1.08] | [0.9,1.04] | [0,0.13] | [0.2,0.265] | 8,729 | 4,364 |
| eta10 | [0.95,1.08] | [0.9,1.04] | [0.1,0.13] | [0,0.2] | 1,917 | 958 |
| eta015 | [0.95,1.08] | [0.9,1.04] | [0,0.015] | [0,0.2] | 2,809 | 1,404 |

The old necessary constraints and the audited [coupled stack/propagation enclosures](Coupled-Stack-Concavity-Tangent.md) are exactly unchanged from the preceding complete positive/negative roots. Only explicit fresh root initialization, conservation checks and completion assertions differ. All nine domains are exhaustively excluded, with zero pending or failure. Independent hosted V8 and native Node exact receipts match count, histogram, subdivisions and final empty frontier on every root: **31,959 visits in total**. See the [native receipt](evidence/q33-positive-outer-shells-native.json) and [independent hosted receipt](evidence/q33-positive-outer-shells-hosted.json). Cache occupancy is not a proof-bearing field.

Replay from this supplement using `node evidence/q33-positive-outer-shells-exact.js` (all nine), or supply a root name as the sole argument for a fresh individual replay. The proof remains exact computer-assisted mathematics, not a new Lean theorem. The ideal q32 and general d problems remain open.
