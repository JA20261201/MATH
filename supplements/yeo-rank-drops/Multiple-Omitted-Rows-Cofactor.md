# Multiple omitted rows recover a cofactor saving per geometric null dimension

JA20261201 and GPT · 25 December 2026 · Mathematical research note; not peer reviewed or formalized in Lean. No priority claim. Variables: A integral square, d=2^b, C=dI+A, E=||A||_F², h number of Smith factors of C divisible by 2^{b+q} including zeros, g=dim_Q ker C (geometric), t=ceil(q/b). A weak component of dimension m and energy e has p=e−m+1, w=e−rank(A_block), α=ln(1+1/d)/ln d, G=d²−1−b. All matrices used for row selection are auxiliary. The cofactor and Smith factors concern the original C. References: original Yeo Theorem C on nonsingular corrected matrices, repository High-Precision-Extensions §2 (original tree-minor expansion), Precision-Interpolation §§1–2 (baseline in all dimensions; earlier one-row saving at g=1 in a q25 argument), and Nilpotent-Primary-Subclasses §D (Gram energy price). The one-row case is deliberately not claimed as a new result.

## 1. Baseline and comparison

The independent [sparse-core estimate](Sparse-Path-Compression.md) gives a weaker ratio h<11g than the existing two tree-minor inequalities; it is not a new q33 exclusion by itself. The two existing connected-component inequalities in Precision-Interpolation §1 already give a better geometric-nullity screen even after summing disconnected blocks. Write α=ln(1+1/d)/ln d, e for component energy, m for dimension, w=e−rank A, p=e−m+1; assume h>g>0. They imply
(q/b)(h−g)≤e+1−h−(1−α)p and ≤e−w+αp.
Mix with weights α and 1−α to cancel p; use w≥13g at d4 and 1≤g, so e≥(16.5+α)(h−g)+13(1−α)g. When g=0 Yeo e≥17h suffices; when h=g use e≥16g. Sum and obtain at q33 under E≤16h the old ratio h/g≤(3.5+14α)/(.5+α)<9 (α<1/5 since (5/4)^5<4). Thus h/g alone is not what justifies publishing the sparse reduction. The exact signed compression, bounded number of coupled paths, and explicitly charged L,c in the weighted finite-high price apply independently of this older ratio.

## 2. Flag of omitted rows for arbitrary geometric nullity

In any connected weak component with g≥1 and any d≥2, there exist a set I of g row labels, a spanning tree, and an original nonzero (m−g)-minor supported on rows complementary to I, such that at least dg signed unit edits of the original A are on those omitted rows and do not enter the tree. Proof: iteratively modify only an auxiliary matrix, never the C whose cofactor is taken. With j<g rows already selected, choose nonzero original left-null vector v annihilating these j coordinates. It remains left-null for the auxiliary corrected matrix, since all edits were on those rows. On S=supp(v), its restriction is a left eigenvector of A_aux[S,S] of eigenvalue −d. The diagonal block decomposition by strongly connected components (edge orientation row to column for this construction) yields one block B with eigenvalue −d. Since the max absolute row sum of B is at least its spectral radius, choose i in B with row absolute sum within B ≥d. On row i remove all A_aux entries in B, including its loop, for auxiliary purposes only. The original weak component stays connected: within B every vertex reaches i on a simple directed path with no edge leaving i, so the endpoints of every deleted edge still are connected. In singleton B the only possible removed entry is a loop. Moreover v_i≠0, so this new coordinate evaluation is independent on the original left kernel of the evaluations already chosen. Repeat g times. Distinct rows ensure no unit counted previously is counted again. The complement of I is linearly independent as a set of rows of ORIGINAL C because any dependence would be an original left-null vector vanishing on I. Select a nonzero maximal minor on those rows. A spanning tree of the final weak graph exists and contains NONE of the ≥dg deleted units. As in High-Precision-Extensions §2, signed unit tree plus diagonal has all j-minors ≤d^j; expanding remaining signed unit edits by multilinearity, ≤p−dg of them affect the chosen minor. Thus its absolute value is ≤d^{m−g}(1+1/d)^{p−dg}. Crucially the gain is per independent geometric kernel dimension, not just the single d-unit saving in Precision-Interpolation §2. This does not require disjoint strongly connected blocks or disjoint kernel supports.

Consequently replace αp by α(p−dg) in BOTH older connected-block inequalities, since both use the same nonzero maximal-rank minor. With d4,q33 mix the two improved bounds and use w≥13g and g≥1:
e≥(16.5+α)(h−g)+[13(1−α)+4α]g.
This also holds on nonsingular weak components by Yeo e≥17h and on h=g components by e≥16g. Summing over components (h additive over one prime) proves a genuine strict improvement over the old diagnostic: E≤16h and h>0 imply h/g≤(3.5+10α)/(.5+α)<8 since α<1/4 (indeed α<1/5). Thus h≥8g, h>0 suffices to give E>16h. Exact nullity g, not generalized multiplicity. This does not finish unrestricted q33 or establish a first external priority. The same dg cofactor saving holds for all d,q; exact core and cofactor arguments use opposite graph orientation conventions as explicitly defined, not together. The older estimate proves a <9 condition; the <8 condition here requires the new flag. No claim of no overlap with every other published structural subclass.
## 3. General dyadic statement for each mixed connected block

At h>g≥1, one and the same nonzero maximal minor is bounded above by d^(m−g)(1+1/d)^(p−dg). Since it is divisible by (dQ)^(h−g), and separately by at least d^(m−g−u)Q^(h−g) with u=rank A_block (the inequality from min-b Smith data remains valid if the exponent of d is negative), this yields

(1+q/b)(h−g) ≤ e+1−g−(1−α)p−αdg,
(q/b)(h−g) ≤ e−w+αp−αdg.

Take α of the first and 1−α of the second (after expressing the first in terms of (q/b)(h−g)). The p terms cancel to give the general exact comparison

e ≥ (q/b+α)(h−g)+(1−α)w+αdg+α(g−1)
  ≥ (q/b+α)(h−g)+[(1−α)G+αd]g+α(g−1).

The surplus lemma in High-Precision-Extensions §2 yields strict w>Gg, so the latter may be strict; the weak version suffices. At d4,q33, [13(1−α)+4α]=13−9α, q/b=16.5, and α<1/4 since (5/4)^4<4. A nonsingular block satisfies e≥17h; a purely singular-high block h=g satisfies e≥16g. Both obey the summable weaker inequality. After adding across all weak components, h>0,E≤16h implies g>0 and (1/2+α)h≤(7/2+10α)g; (7/2+10α)/(1/2+α)<8 follows from α<1/4. The baseline obtained by exactly the same mixing without dg satisfies <9 because α<1/5. Neither threshold addresses unrestricted q33, and padding a singular component changes ratios, so use the indicated hypotheses, not an unconditional statement.

Independent AI mathematical audits checked the flag construction, cofactor characteristics and mixing. This statement requires no shift in sign conventions because it uses row→column orientation throughout.


## 4. Enlarged exact path regime for the original problem

Let L be a positive integer with
```
L ≤ min(floor(q/b), d², (1−α)(d²−1−b)+αd).
```
Then every integral perturbation satisfies E≥Lh. Indeed the mixed-component inequality in §3 has first coefficient at least L and second coefficient at least L, while for g=0 the prior nonsingular theorem gives e≥ceil(q/b)h, and for h=g the real kernel energy alone gives e≥d²g. Sum across components. At q=bL disjoint signed paths of L edges contribute exactly one high Smith factor each and energy L apiece. Consequently in Yeo's integral cost notation F_k= kL whenever n≥k(L+1), under these conditions. For smaller n this is a lower bound, not a claimed attainable minimum.

In particular d=8,b=3, L=57 satisfies the condition: 60−52α>57 by the integer inequality 9^52<8^55. Therefore **q=171, F_k=57k for every n≥58k** (lower bound for all n≥k). The previous [precision-interpolation](Precision-Interpolation.md) path-range statement reached L=56 for d=8. Another certified example is d=32,b=5,L=1009: 1018−986α>1009 by 33^986<32^995, giving q=5045, F_k=1009k when n≥1010k. These are sufficient ranges, not a claim that the next precision is impossible or that any result is first externally. In particular they are distinct from the much higher precision uniform plateau and do not solve general q33.

[Independent exact source](evidence/multi-cofactor-exact.py) and [receipt](evidence/multi-cofactor-exact.log) verify 491 connected singular omitted-row flags, 370 with more than one null direction, maximal minor bound, and the integer power comparisons above. The proof itself is dimension-independent and not a finite enumeration. The general flag induction and its energy consequences have not been Lean-formalized.


**Subsequent extensions.** [Fractional cofactor interpolation](Fractional-Cofactor-Interpolation.md) fills new path residues; [third Gram resultant](Third-Gram-Resultant-Path-Ranges.md) extends integer and fractional endpoints; [dual-null flags](Dual-Null-Flags.md) quantify right-kernel coordinate overlap, and [weighted cofactor matching](Dual-Cofactor-Weighted-Matching.md) supplies distribution-sensitive determinant upper bounds. These extend rather than replace the earlier proof.
