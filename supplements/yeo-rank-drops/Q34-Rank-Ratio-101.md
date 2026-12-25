# q34 saturation on the enlarged rank-ratio class r1≤1.01 R

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete computer-assisted proof, with independent mathematical and source audits and exact native/hosted replays. Unrestricted q34 and the entire 33/32 fringe remain open. This extends the [previous rank-bounded complement](Q34-Rank-Bounded-Subclass.md) and uses the [new kernel discriminant penalty](Kernel-Discriminant-Torsion-Penalty.md).

Let d=4, A integral square, C=4I+A, E=||A||²_F, h count Smith factors of C divisible by 2^(q+2) including zero factors, s=dim ker C, H=h−s. Orthogonal split A=[−4I_s,U;0,X]. Set R=E−16s, r1=rank X, b1=r1/R when R>0. For all q≥34, **if r1≤101R/100, then E≥16h**. Equality in the class occurs only A=−4P for an orthogonal projection P of rank h with integral 4P; this converse example attains cost 16k for desired drop k.

## 1. Covered domain and exact segmented replay

The previous certificate excludes E≤16h,h>a (a algebraic multiplicity of −4) in the region b1≤1. Its compact domain proof, interval operators and all necessary scalar resources apply unchanged to the larger fringe 1≤b1≤33/32: b2∈[.45,33/32], η∈[0,.25], |τ|≤1.1, and b2≤b1. The prechecks verify the same q34 requirements q_j=34,32 with strict outward lower q_j*.6931/16.

The following two prefixes are intentionally **unfinished** in the full fringe, not certificates of closure. They are used only to identify the exact remaining region.

1. [Original source from zero](evidence/q34-fringe-prefix-300000.js) reached 300,000 visits (cap), 150,007 splits, 149,993 terminals, 15 remaining boxes, no tiny unresolved failure. [Raw checkpoint](evidence/q34-fringe-prefix-300000.json). Prefix predicate is the original audited q34 checker, including its original FM and entropy tests.
2. [Correlated continuation source](evidence/q34-fringe-correlated-prefix-450000.js) starts precisely the ordered raw pending boxes and cumulative counts from step 1. Only the [audited correlated spectral–trace rows](Q34-Correlated-Row-Integration.md) are added; earlier predicates and bisection unchanged. The absolute cap is 450,000. [Raw checkpoint](evidence/q34-fringe-correlated-prefix-450000.json) has 225,007 splits, 224,993 terminals, 15 remaining boxes and no tiny failure. Native and independently hosted V8 continuation results are identical including every ordered pending box, counters and cache count. The prefix was machine-preserved, not transcribed. Both satisfy count=steps+terminals and pending=steps+1−terminals. Geometry checks confirm each pending box inside the original root and pairwise disjoint interiors.

Intersect all 15 pending boxes of step 2 with b1≤1010000000/10^9. Set the first coordinate upper endpoint to the minimum with 1010000000 and discard only empty intervals. Programmatic clipping gives [exact ordered eight roots](evidence/q34-fringe-101-clipped-roots.json), retaining every shared boundary. Every feasible point of the narrower fringe not already pruned must belong to one of these roots. The other seven pending boxes are not asserted pruned outside the narrower region.

## 2. Complete clipped forest

The [isolated source](evidence/q34-fringe-101-clipped.js) initializes only those eight roots and uses all correlated-prefix predicates unchanged, plus the independently audited first-unfiltered kernel determinant penalty. For d4, α=4ln2−1, ρ=2^i, i=0,…,9, c=1+i ln2, a=α/c, subtract the maximum of zero and the outward lower of

    (b1−1−η/16−aρη)/(2+2a)

from U1 before the rank/entropy/linear resource tests. This is the weaker of the two established penalty formulations, and is a separate lattice determinant charge, not a second entropy penalty. First filtered and both second-power direct bounds are unchanged. The divisor and coefficient lower signs are checked.

The [exact completed receipt](evidence/q34-fringe-101-clipped-result.json) has **45,480 visits, 22,736 splits, 22,744 terminal boxes, zero pending**. Hist=[0,549,14,163,0,0,6647,0,15371,0]. Native Node and independent hosted V8 runs agree exactly. Forest invariants count=2steps+8 and terminal sum=steps+8 passed. Prechecks, coverage and source diff were independently audited. The published sources normalize only whitespace from those executions; in the final source the temporary wall-time guard is removed for reproducibility, retaining the visit cap and all final assertions.

Use [three-stage replay script](evidence/q34-fringe-101-replay.py) from the evidence directory with Python and Node.js installed:

    python q34-fringe-101-replay.py

The first two stages are expected to terminate with their recorded cap errors; the wrapper requires exact raw JSON equality, verifies the ordered handoff and the clipping, and only accepts the third stage if fully closed. On slow machines this can take several minutes. All stages use exact integer interval arithmetic. The third-stage normalized source SHA-256 is `202d109d765956b0c325ee9fedda50ab6bc8452c3aa183322fe2f0a33f99d28e`; all sources/raw receipts are in the supplement checksum manifest.

Thus E≤16h,h>a is excluded whenever b1≤101/100. If h≤a then Schur gives E≥16a≥16h. Equality forces a=h, all other eigenvalues zero and zero off-diagonal Schur energy, hence A=−4P as claimed. Modulus monotonicity extends q≥34. No full Lean proof is asserted.

## 3. Dimension-independent consequences

For any strict q34 counterexample E<16h, the [q35 resource simulation](Precision-Resource-Interpolation.md) gives R>512H/33. The new class requires δ=r1−R>R/100. The [three-log Gram surplus](Three-Log-Gram-Resource.md) gives W=E−rank A>13.186a≥13.186s; hence δ=15s−W<907s/500. Therefore s/H>2560/29931>1/12. The q34 plateau holds whenever s≤H/12, with no extra spectral conditions. The equality classification is not asserted by this strict-counterexample argument alone.

A second sufficient condition from the [global kernel discriminant rank bridge](Kernel-Discriminant-Rank-Bridge.md) is 100 floor(ln J)≤R, where J=|4D_K|. A third is that the total local Gram shortage Σ max(0,15a_i−W_i)≤R/100 over support SCCs, because W≥ΣW_i and a≥s.

For 4≤q≤34, write t=q−2. Under E<16h, simulation of the q35 resources gives R/H>16t/33. Outside the enlarged rank class, δ>R/100 and δ<907s/500 imply s/H>80t/29931. Since E/h=(16 s/H+R/H)/(1+s/H), increasing in both variables when R/H<16, one obtains the strict lower

    E/h > 15792t/(29931+80t).

Inside the enlarged class, q34 resource simulation works exactly as before: if R≤16H·t/32, the old and new deterministic constraints hold because the unfiltered lattice penalty depends only on d,b1,η, not q, and q34 transfer/group requirements hold after normalization. Thus for q<34 in the class E/h>t/2, and at q34 E≥16h. Combining gives a universal lower at smaller q by the minimum of these two coefficients. In particular at q34,

    F_k ≥ min(16k, floor(505344k/32491)+1).

One can also use W≥13a+2c from the [local all-multiplicity theorem](Local-Gram-Surplus-All-Multiplicity.md). In the excluded class a≥s and c≥1, so δ≤2(s−1); outside the class s>R/200+1. With x=512/33 this gives H<(h−1)/(1+x/200) and E>16h−(16−x)(h−1)/(1+x/200)=(13824h+400)/889. Thus the maximum of the two integer lower bounds (and any stronger previous fixed-k theorem) is valid. These are unconditional all-order improvements at q34, not a proof of its exact plateau for all k.

The larger fringe 1.01<b1≤33/32 still has unresolved boxes and is not claimed closed.
