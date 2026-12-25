# q33 nonpositive trace and low second-rank domains

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem.** In the d=4 integral rank-drop problem at q≥33, the saturation inequality E≥16h holds, without dimension or drop-count restrictions, when the normalized trace tau≤0 or b2≤.785 in the positive residual case R>0. For R=0 the existing elementary projection reduction applies. This improves the [q33 outer-ratio theorem](Q33-Exact-Outer-Ratio-Certificate.md), which already excludes b1≤.9 or b1≥1.12. No general q33 threshold or new Lean count is asserted.

## 1. Reduction and exact domains

Use the normalized quantities and reduction in [the unrestricted q34 proof](Q34-Unrestricted-Saturation.md) and [q33 compact-domain theorem](Q33-Compact-Outer-Domain.md). A potential counterexample to saturation, including equality off the projection class, must have E≤16h, h>a, R>0, positive transferable ranks, b2≤b1, eta≤.26, and |tau|≤1.15. The two outer-ratio exact certificates have already excluded b1≤.9 and b1≥1.12 for all traces. Thus only the closed central interval [.9,1.12] needs checking for the two new cases.

The nonpositive-trace root is [.9,1.12]×[.45,1.12]×[0,.26]×[−1.15,0]. The positive low-second-rank root is [.9,1.12]×[.45,.785]×[0,.26]×[0,1.15]. In each, order (b1,b2,eta,tau). The exact rank/trace clamps are necessary conditions. In particular the first root's trace bound clips to −1.058300525 as an outward exact fixed-point bound; it is not an additional assumption. These rectangles are fresh complete roots, not the remaining boxes of an unfinished central run. Their union with the already-published outer classes proves the stated subclasses.

## 2. Enclosure improvements and complete replays

Use all the audited strong12 necessary constraints in the [outer-ratio certificate](Q33-Exact-Outer-Ratio-Certificate.md). The only predicate changes are the independently audited [stack concavity tangent and coupled two-rank reverse propagation](Coupled-Stack-Concavity-Tangent.md). The former takes a minimum of the old valid stack upper with a fixed-L tangent upper, the latter replaces a loose future rank lower by the maximum of two valid affine lower bounds. Both preserve all feasible candidates, and the corrected positive-horizon condition remains intact. No new determinant is charged twice.

The [standalone exact source](evidence/q33-center-nonpositive-low-b2-exact.js) runs both complete rectangles using BigInt outward arithmetic. Closed bisection and necessary clamps preserve all actual candidates. It verifies exact interval tails and prechecks, tree conservation, and both final zero-pending conditions. Native counts:

| Domain | Visits | Splits | Terminal leaves | Pending |
|---|---:|---:|---:|---:|
| Nonpositive trace | 2,261 | 1,130 | 1,131 | 0 |
| Positive trace, b2≤.785 | 463 | 231 | 232 | 0 |

See the [native receipt](evidence/q33-center-nonpositive-low-b2-exact.log) and [independent hosted receipt](evidence/q33-center-nonpositive-low-b2-hosted.json). All proof-bearing fields match (counts, histograms, splits and empty remaining boxes); cache occupancy is not a proof-bearing statistic.

Replay from this supplement with `node evidence/q33-center-nonpositive-low-b2-exact.js`.

## 3. Remaining problem

Combined with the outer-ratio theorem and the compact prechecks, a q33 below-saturation candidate must lie in .9<b1<1.12, b2>.785, tau>0. No incompletely processed central prefix or sample screen is used to claim these new domains. The complete general q33 problem, q32 ideal cutoff and general d remain open. The result is a written, exact computer-assisted proof, not an additional Lean theorem or peer-reviewed claim.
