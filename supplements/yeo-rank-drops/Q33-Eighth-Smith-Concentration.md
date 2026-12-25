# Precision 33: an eighth-unit Smith concentration bound

JA20261201 and GPT. Computer-assisted result; not peer reviewed.

In the integer matrix model and notation of [the quarter-unit bound](Q33-Smith-Profile-Concentration.md), let H count finite Smith valuations at least 35. Let U sum their excess above 35 and the excess above 2 of the finite valuations below 35. Write δ=16h−E, with h including the zero Smith factors. In every dimension and for every rank-drop order, a positive deficit implies

    265δ + 128U < 16H.

Thus H ≥ 8U+17. More precisely, U ≤ floor((16H−265δ−1)/128); a negative upper bound excludes a positive deficit altogether. If B valuations lie outside {0,1,2,35} and B₂ of them lie in [4,34] or [37,∞) (finite only), then B+B₂≤U, so H≥8(B+B₂)+17. These are necessary conditions, not constructions. H is the number of *high finite factors*, not the dimension or the total number of factors. We neither classify the ν=35 factors nor prove saturation for all profiles.

**Two easy-to-test windows.** If H≤24, a positive deficit forces U=0: every finite valuation belongs to {0,1,2,35}. If H≤32, then U≤1: at most one exceptional factor, of valuation 3 or 36, can occur. These statements concern H=h−g, not h or k; an allowed profile need not be realizable.

**Proof.** With transfers and residual energy as in [the earlier reduction](Q33-Twelve-Transfer-Gap.md), R=16H−δ>0, T₁=33H+U and T₂≥31H. The second target 16T₂≥31R is automatic for δ>0. We exclude the simultaneous lower targets (T₁/R,T₂/R)≥(265/128,31/16) componentwise by an outward-rounded integer interval cover. Only the target constants change from the quarter-unit test. The root rectangle, the independently audited primitive predicates, and the intrinsic bound H/R>1/16 remain unchanged; the lower approximation 0.6931 to log 2 weakens the required targets and therefore does not exclude admissible boxes spuriously. Failure of the first target implies 128(33H+U)<265(16H−δ), as asserted.

**Replay scope.** [DFS](evidence/q33-low-surplus-dfs8.js) and [BFS](evidence/q33-low-surplus-bfs.js) use the same SHA-pinned interval predicates but implement their traversals separately. From the evidence directory, run `node q33-low-surplus-dfs8.js` and `node q33-low-surplus-bfs.js 8`. DFS and BFS are not independent derivations of the reduction or primitives. [Lean arithmetic](../../lean/Cycle76LowSurplus8.lean) states only the elementary conditional integer implications, not the analytic or computational proof.

Both traversals closed 32,007 boxes (16,003 splits, 16,004 excluded leaves). Their leaf histograms agree exactly: [0,1614,0,5,0,0,330,0,14055,0]. [Depth-first receipt](evidence/q33-low-surplus-dfs8.log); [breadth-first receipt](evidence/q33-low-surplus-bfs8.log).
