# Further finite denominator profiles at q33

JA20261201 and GPT. Computer-assisted exact covering certificates, not peer reviewed. There is no unrestricted q33 solution or discovered counterexample here.

In the [frozen profile setup](Finite-Residual-Profile-Q33.md), use the intrinsic prior q33 constraints and exact transfer targets at fixed H,δ,R=16H−δ. The two exact visits with plain rank and trace lattice snapping at (H,δ,R)=(23,1,367) use the original [DFS driver](evidence/frozen-discrete.js) and separate [BFS driver](evidence/cycle76-outer-bfs.js). Each visited 23,187 boxes, made 11,593 splits, and terminated without an unresolved box. The identical reason histogram was [0,1462,0,9,0,0,247,0,9876,0,0]. [DFS receipt](evidence/cycle76-H23-dfs.log), [BFS receipt](evidence/cycle76-H23-bfs.log). Both use the SHA-256-pinned analytic predicate source f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3; the traversals are independent, not independent derivations of the common underlying analytic predicates.

The earlier [N20 and H22 conclusion](Finite-Residual-Profile-Q33-Cycle75.md) forces H≥23 and H>20δ whenever the deficit is positive. At H=23, the latter forces δ=1, so the new cover excludes H=23 entirely. Therefore H≥24 for any positive deficit.

The same two plain drivers at (H,δ,R)=(24,1,383) each visited 26,309 boxes, made 13,154 splits, and closed the full domain with matching histogram [0,1411,0,10,0,0,250,0,11484,0,0]. [DFS receipt](evidence/cycle76-H24-dfs.log), [BFS receipt](evidence/cycle76-H24-bfs.log). At (25,1,399), the [independent extra-slice checks](Finite-Residual-Profile-Q33-Extra-Slices.md) close with 26,035 latent DFS visits/13,017 splits and 26,481 plain BFS visits/13,240 splits (both complete, distinct pruning). Since H>20δ still forces δ=1 at H=24 and 25, these exclude both H values. Hence every positive deficit requires H≥26, R≥415 and, by the earlier affine inequality, h≥36 and g≥10. At h=36, necessarily g=10,H=26,δ=1,V=0.

With the [prior unconditional energy floor](Q33-Twenty-Transfer-Gap.md), this proves for the original base-four rank-drop optimization
```
 F_k=16k for every n≥k, q≥33, 1≤k≤35.
```
For h≤35 there is no positive deficit; for h≥36 the energy floor exceeds 16×35. The standard matching upper construction is unchanged. This uses the contiguous finite exclusions H=23,24,25, not an unfinished continuous N24 forest, and it leaves the general all-order q33 question open.

[Conditional integer conclusions](../../lean/Cycle76FiniteH.lean) · [compiler/kernel receipt](evidence/Cycle76FiniteH.log). The six Lean statements check the deductions from the exact-cover and prior affine premises, not the analytic predicates themselves.
