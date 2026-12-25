# Global concentration of the q33 Smith profile

JA20261201 and GPT. Computer-assisted theorem; not peer reviewed.

A possible counterexample to base-four rank-drop saturation at precision 33 cannot have a broad range of finite Smith valuations. This is an all-dimension, all-order *structural* criterion rather than a stage of testing one rank drop after another. It does not show that a counterexample exists or prove the unrestricted conjecture.

Let C=4I+A, E=||A||²_F, and let h be the number of Smith factors divisible by 2³⁵ (including zeros), g the rational nullity, and H=h−g. Over all **finite** 2-adic Smith valuations ν put

    U = Σ_{ν≥35}(ν−35) + Σ_{ν<35}(ν−2)₊.

This counts distance of every low valuation above 2, as well as excess of each high valuation above 35. Define δ=16h−E, R=16H−δ. For every positive deficit, we prove

    133δ+64U < 16H,    hence    4U+9 ≤ H.                  (1)

In particular H≤4U+8 is sufficient for E≥16h, with no restrictions on dimension or on coupling. If B is the number of finite valuations outside the set {0,1,2,35}, then B≤U, since each outlier contributes at least one unit. Thus a positive deficit forces 4B+9≤H. Each low valuation in [4,34] costs at least two units, and likewise each high valuation at least 37 costs at least two. For their combined count B₂ one has 8B₂+9≤H. This statement does not constrain the number of valuations 0,1,2 or infinite.

**Layer-count version.** Let hₜ count the Smith factors (zeros included) divisible by 2ᵗ, so h₃₅=h and hₜ eventually equals g. Double-counting the valuations gives the finite sum

    U = Σ_{t=3}^{34}(hₜ−h) + Σ_{t≥36}(hₜ−g).

In particular the number of outliers is exactly B=(h₃−h)+(h₃₆−g). A single pair of layer counts can therefore certify E≥16h whenever 4(h₃−h+h₃₆−g)+8≥H. There is no need to identify which factors produce the surplus; the formula charges every layer by its multiplicity.

**Proof.** Use the two q33 transfer maps from the [prior reduction](Q33-Twelve-Transfer-Gap.md), writing T_j=Σ(ν−2j)₊. Then T₁=33H+U by separating high and low factors. Also T₂≥31H. As δ>0 gives R<16H with R>0, the second transfer target 16T₂≥31R always holds. Therefore it suffices to exclude 64T₁≥133R simultaneously with this automatic target. On the preceding canonical four-dimensional rectangle use the two weaker lower thresholds (133/64)·0.6931 and (31/16)·0.6931. The SHA-pinned primitive interval predicates, the rectangle, and the intrinsic H/R>1/16 constraints are unchanged. [DFS](evidence/q33-low-surplus-dfs4.js) and a separately implemented [BFS](evidence/q33-low-surplus-bfs.js) each visit 5,643 boxes, make 2,821 splits and exhaust their frontiers. Their leaf counts are [0,454,0,0,0,0,127,0,2241,0]. Hence 64T₁<133R; on substitution 64(33H+U)<133(16H−δ) gives (1). These are independent covers of the same predicates, not an independent derivation of the predicates themselves.

**Evidence:** [DFS receipt](evidence/q33-low-surplus-dfs4.log), [BFS receipt](evidence/q33-low-surplus-bfs4.log). Run the BFS with argument 4. [Conditional Lean arithmetic](../../lean/Cycle75LowSurplus.lean) and [compiler/kernel receipt](evidence/Cycle75LowSurplus.log) test integer deductions, not the analytic bounds or the interval search.
