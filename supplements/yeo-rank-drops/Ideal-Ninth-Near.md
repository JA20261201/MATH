# Ninth rank drop: at most one unit from the ideal plateau

JA20261201 and GPT · Written proof and independently replayed exact finite covers. Not peer reviewed or end-to-end Lean; no priority claim.

**Theorem.** In the original d=4 matched-error matrix problem, 143≤F₉≤144 for every n≥9 and q≥32. At q32 any hypothetical counterexample to F₉=144 must have E=143, h=9, geometric and algebraic multiplicity of −4 both five, H=4 and R=63. In fact one strong diagonal block must have geometric and algebraic multiplicity five. No actual E143 matrix or feasibility of that last branch is claimed.

The upper bound is the diagonal deletion witness with nine entries −4. The earlier [two-finite-factor reduction](Ideal-Two-Finite-Drops.md), [eighth theorem](Ideal-Eighth-Final.md) and integer energy inequalities give, for a proposed E≤143 counterexample with h≥9, s≥4, H=h−s≥3, R=E−16s>15H. Thus h=9 and the nine possibilities are (s,H)=(4,5),(5,4),(6,3), at reserves 76…79, 61…63, 46…47 respectively. The [joint defective flag proof](Ninth-Defective-Joint-Flag.md) rules out all nine whenever the −4 spectrum is defective. There is no assumption on the ambient dimension. In the semisimple s=4 case, either all strong diagonal blocks have geometric nullity ≤3, or exactly one has nullity four; by the [general local bound](Defective-Four-All-Reserve.md) and [SCC composition](SCC-Primary-Composition.md), L32≤2E+1≤287, contradicting the high count requiring at least288.

**Remaining semisimple exact covers.** Use the established q32 transfer and group inequalities from [eighth near](Ideal-Eighth-Near.md). Change the high count to 9, the rank cap to r≤R+8 for s=5 or R+10 for s=6 (from w≥sF(16)>13.23645s), and the shared glue lower bounds to L≥max(0,18−2c,9−c), L≥32H+2s−2J−V. Write c=r−rank(X²), J for the rank of the nil shadow, m for the residual degree, V the valuation at −4 and α the constant valuation. Apply the separate direct Gram budgets, the orbit inequality, the previously verified cyclic rule and Schur/trace AM–GM; no two necessary budgets are added. The pinned older q32 transfer engine's precheck establishes r>.7R, rank(X²)>.45R and η<.3 at each of the four closed parameters. Only η is subdivided; all initial discrete rank and trace roots are included. In each cover the midpoint children overlap at their shared boundary, and their leaves plus splits satisfy the full conservation identities.

The s6 cases need only the already published round-81 facets. Primary [s6 source](evidence/q32-ninth-s6.js) and [receipt](evidence/q32-ninth-s6.log) close both; the [independent no-cyclic test](evidence/ninth-s6-independent-final.js) and [receipt](evidence/ninth-s6-independent-final.log) use explicit integer glue enumeration. The s5 cases R61,62 use [primary source](evidence/q32-ninth-s5-through-62.js) ([receipt](evidence/q32-ninth-s5-through-62.log)) and [independent explicit-L source](evidence/ninth-s5-independent-through-62.js) ([receipt](evidence/ninth-s5-independent-through-62.log)), including the strengthened middle angular and two-factor charges. These are exact outward enclosures of every root, not numerical point samples.

| s | H | R | initial roots | primary visits | primary splits | primary leaves | independent visits | independent splits | independent leaves |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 4 | 61 | 79705 | 79901 | 98 | 79803 | 79963 | 129 | 79834 |
| 5 | 4 | 62 | 83512 | 84920 | 704 | 84216 | 85118 | 803 | 84315 |
| 6 | 3 | 46 | 45894 | 46474 | 290 | 46184 | 46440 | 273 | 46167 |
| 6 | 3 | 47 | 47930 | 50918 | 1494 | 49424 | 50922 | 1496 | 49426 |

All eight runs close with zero pending. See the [independent scope and arithmetic review](evidence/cycle82-independent-audit.md). The only unexcluded case of the parameter reduction is s5,R63,E143. Exploration in that domain leaves pending intervals and is not a counterexample or a complete proof. Thus 143≤F₉≤144 at q32 and monotonicity gives the same bounds at higher q. The earlier theorem for q≥33 through the corresponding fixed number of drops also remains available.

**Strong-core reduction.** For the last global semisimple branch, exceptional multiplicity adds over the strong diagonal blocks. The minimal polynomial of each invariant subquotient divides that of the full matrix; consequently the −4 eigenvalue in each is semisimple. If every geometric nullity is ≤4, at most one is four (total algebraic multiplicity five) and the published general local length bound plus twice the coupling energy gives L32≤2E+1≤287. Otherwise exactly one block has both multiplicities five and the others are nonsingular. Its local reserve is at most63 and it must violate S32≤2R+1. No larger-nullity local theorem has been proved here.

[Conditional integer verification](../../lean/Cycle82Local.lean) · [compiler and kernel receipt](evidence/Cycle82Local.log). No full matrix Lean claim.

**Later exact result:** [complete ninth theorem](Ideal-Ninth-Final.md) excludes the final s5 R63 branch and proves F₉=144 at q≥32.
