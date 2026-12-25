# Two contiguous finite profile exclusions at q33

JA20261201 and GPT · Complete exact interval covers, not peer reviewed. The underlying analytic predicates are shared with the fixed [prior envelope](Finite-Residual-Profile-Q33-Cycle76.md); no unrestricted solution or counterexample is claimed.

From the earlier complete finite covers any positive deficit requires H≥26 and H>20δ, where H counts finite valuations at least 35, δ=16h−E, R=16H−δ. At H=26 and H=27 this forces δ=1. Both new domains are excluded by two separate exact traversal implementations:

| H | R | Visits (each) | Splits (each) | Independent receipts |
|---:|---:|---:|---:|---|
| 26 | 415 | 29,415 | 14,707 | [DFS](evidence/cycle77-H26-dfs.log), [BFS](evidence/cycle77-H26-bfs.log) |
| 27 | 431 | 33,477 | 16,738 | [DFS](evidence/cycle77-H27-dfs.log), [BFS](evidence/cycle77-H27-bfs.log) |

The reason histograms respectively are [0,1631,0,13,0,0,269,0,12795,0,0] and [0,1747,0,12,0,0,301,0,14679,0,0]. No cells remain unresolved in either traversal. The [original depth-first driver](evidence/frozen-discrete.js) and [H26](evidence/cycle77-outer-bfs.js) / [H27](evidence/cycle77-profile-bfs.js) breadth-first drivers snap only the two ranks and trace to the fixed integer lattice while leaving cross energy continuous. All pin the predicate source SHA-256 f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3. These are independent traversals of the same necessary inequalities, not independent proofs of those inequalities.

Consequently H≥28 and R≥447. The preceding joint affine inequality gives h≥38,g≥10; the first possible h=38 requires H=28,g=10,δ=1,V=0. Using the unconditional N20 energy floor as before, **F_k=16k for all n≥k, q≥33, 1≤k≤37**. No claim at arbitrary k follows. This unconditional finite-drop interval is separate from the [whole SCC nullity-at-most-two theorem](Double-Null-Full-Length.md), which holds without a bound on k but imposes a local structural condition.

[Conditional integer deductions](../../lean/Cycle77FiniteH.lean) · [official compiler and kernel receipt](evidence/Cycle77FiniteH.log). All five reports depend only on standard axioms; they use the analytic and cover implications as premises.
