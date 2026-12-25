# Seventeen exact q33 rank drops and the next-nullity obstruction

JA20261201 and GPT. Computer-assisted written proof; not peer reviewed.

At d=4 and every q≥33, F_k=16k for k≤17 in every dimension n≥k. The q33 case improves the [twelve-drop theorem](Q33-Continuous-Transfer-Gap.md). It applies to arbitrary coupling and does not prove the plateau for unbounded k.

Use the same q33 definitions: E is the squared Frobenius energy of the integer perturbation, g is the true nullity of the corrected matrix, and h counts Smith factors divisible by 2^35 including zeros. Set H=h−g, δ=16h−E and R=E−16g=16H−δ. T_j sums (ν−2j)_+ over the finite Smith valuations. Let V sum ν−35 over finite ν≥35 and (ν−4)_+ over finite ν<35.

**Transfer step.** Suppose δ>0. By the previous q33 reduction, R>0, H/R>1/16 and every surviving parameter lies in the closed box [.95,1.07]×[.90,1.04]×[.025,.1]×[.03,.2]. For each j=1,2, the normalized unfiltered and filtered transfers are bounded below by T_j ln(2)/R. If neither 191T₁<396R nor 191T₂<372R holds, these lower bounds are respectively at least 396 ln(2)/191 and 372 ln(2)/191. The [exact interval driver](evidence/q33-transfer-12.js) replaces only the two transfer targets of the pinned q33 predicates; all other intrinsic q33 bounds remain unchanged. It covers the entire preceding box from one root, using outward rounding and the conservative 0.6931 lower bound for ln(2). The DFS receipt has 15,159 visits and 7,579 splits, hence 7,580 leaves; all leaves close. The terminal histogram is [0,1028,0,6,0,0,214,0,6332,0]. This proves the disjunction. The prior proof documents the model, the two transfer maps and the binding of their lower bounds to these predicates.

**Integer step.** Both T₁≥33H+V and T₂≥31H+V. The first alternative gives 396δ+191V<33H directly. The second first yields 372δ+191V<31H, hence 12δ<H; adding 24δ<2H produces the very same strict bound. Since all counts are integers and V≥0, g+12δ+1≤h. In the [support–orbit bound](Joint-Support-Orbit-Q33.md) substitute this for g:

    15823069338δ ≤ 41992313600g − 10591534669h
    519730832538δ ≤ 31400778931h − 41992313600.

Thus E≥(16−31400778931/519730832538)h≥15.93958h unconditionally, and a positive deficit requires h≥18. For h≥18 this energy bound already exceeds 16×17. Therefore E≥16k whenever k≤17 and h≥k; diagonal deletion attains it for n≥k, and monotonicity carries the conclusion to all larger q.

**Small nullity and first possible deficit.** If g≤4, a deficit would force h≥g+13, contradicting the affine bound above. When g=5 the same bound forces h≤18 because 5×41992313600−19×10591534669=8722409289<15823069338. Consequently at g=5 the only possible deficit has (h,H,δ,V)=(18,13,1,0). Conversely at h=18 any deficit forces g=5: the strong bound gives g≤5, the g≤4 case is excluded. Thus at this first possible h every finite Smith exponent is at most four or exactly 35. Existence of such a matrix is not asserted. No all-k or ideal q32 conclusion follows.

**Residual-budget consequence.** Every positive deficit satisfies H≥13 and 12δ<H. Hence 12R=192H−12δ>191H and R≥207. If R≤207, necessarily R=207, H=13, δ=1, and the stronger 396δ+191V<33H forces V=0. This holds even when h is not fixed. Combined with the [uniform same-precision dimension reduction](Exterior-Completion.md), any example with residual at most 207 has a representative of dimension strictly below 177.4×207, still with residual 207 and exactly this finite Smith profile. No existence or nonexistence for that first residual is claimed.

**Reproduction.** Keep the [pinned interval predicates](evidence/q33-entropy-box-enhanced.js) in the same directory as both drivers; their SHA-256 must be f577daf77de9b76ee0880d932a566bb7ffe3c2bbe1d37e9ce33f9289a7d7d0b3. Run `node q33-transfer-12.js` and `node audit12.js` in that directory. The [depth-first receipt](evidence/n12.log) and [independent breadth-first driver](evidence/audit12.js) with its [receipt](evidence/audit12.log) provide separate traversals of the same predicates, not independent proofs of those predicates. The [Lean module](../../lean/Cycle73Twelve.lean) concerns only the conditional integer consequences, not the interval exclusion or the matrix-to-Smith transfer.
