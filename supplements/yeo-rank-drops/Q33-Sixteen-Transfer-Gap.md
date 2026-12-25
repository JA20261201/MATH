# A stronger finite q33 transfer obstruction

JA20261201 and GPT. Computer-assisted written proof; not peer reviewed.

For Yeo's model with grid parameter d=4 and precision q≥33, every admissible rank drop k≤23 has exact cost 16k whenever n≥k. This result by itself leaves unbounded k open.

**Reduction.** Use the definitions and matrix-to-transfer reductions of [the twelve-transfer result](Q33-Twelve-Transfer-Gap.md). At q=33 let h count Smith valuations at least 35 including the zero factors, g be the rational nullity, H=h−g, E the integer perturbation's squared Frobenius norm, δ=16h−E, R=E−16g=16H−δ, T_j=Σ(ν−2j)₊ over finite valuations and V=Σ_{ν≥35}(ν−35)+Σ_{ν<35}(ν−4)₊ over finite valuations. Assume δ>0, so H/R>1/16 and R>0. Every unresolved parameter point lies in the closed box [0.95,1.07]×[0.90,1.04]×[0.025,0.1]×[0.03,0.2]. The earlier reduction bounds the two transfer quantities below by T₁ ln 2 / R and T₂ ln 2 / R.

**Exact cover.** If 255T₁≥528R and 255T₂≥496R, those lower bounds are at least (528/255) ln 2 and (496/255) ln 2. Start from the pinned q33 predicates, SHA-256 f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3, and replace only the two transfer targets by (528/255)·0.6931 and (496/255)·0.6931 (retaining intrinsic H/R>1/16). Since 0.6931<ln 2, rejecting these weaker necessary conditions suffices. From the single closed box, exact outward-rounded DFS visits 29,575 boxes, with 14,787 splits and no pending boxes. Terminal histogram [0,1527,0,8,0,0,305,0,12948,0] has 14,788 leaves. A separate BFS traversal of the same predicates returns identical counts. This proves 255T₁<528R or 255T₂<496R. Place the drivers dfs16.js and bfs16.js beside q33-entropy-box-enhanced.js and invoke each with Node. This is not an independent proof of the shared matrix-to-interval predicates.

**Integer step.** T₁≥33H+V and T₂≥31H+V. The first alternative immediately gives 528δ+255V<33H. The second gives 496δ+255V<31H, hence 16δ<H; adding 32δ<2H gives the same common inequality. In particular H≥16δ+1+⌊255V/33⌋. Substitution into the published affine inequality 15823069338δ≤41992313600g−10591534669h gives 687700086938δ≤31400778931h−41992313600. Thus E≥15.95433h, and for positive deficit, h≥24. For h≤23 we have E≥16h; for h≥24 the unconditional bound gives E>16·23. Hence E≥16k whenever h≥k and k≤23; diagonal deletion attains equality for every n≥k. Monotonicity extends the bound to q≥33.

**Residual profile.** Every positive deficit requires g≥7 and R≥271. At h=24 necessarily (δ,g,H,V)=(1,7,17,0); at R=271 necessarily (δ,H,V)=(1,17,0) regardless of h. These are necessary conditions, not existence statements. V>0 forces h≥33, g≥9 and R≥383 by substituting H≥16δ+8 into the residual and affine bounds. Thus even before any discrete refinements, a deficit at h≤32 can have only finite valuations ≤4 or exactly 35.

All twelve conditional arithmetic deductions in N16.lean check with Lean 4.37.1, using only propext, Classical.choice and Quot.sound. The box cover and the reduction from the matrix problem are not proved by that module.

[Depth-first driver](evidence/dfs16.js) · [receipt](evidence/dfs16.log) · [breadth-first driver](evidence/bfs16.js) · [receipt](evidence/bfs16.log) · [conditional arithmetic](../../lean/Cycle74Transfer16.lean) · [compiler/kernel receipt](evidence/Cycle74Transfer16.log).
