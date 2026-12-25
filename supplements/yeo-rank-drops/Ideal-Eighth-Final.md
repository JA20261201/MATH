# Eighth rank drop: exact ideal plateau in every dimension

JA20261201 and GPT · Written proof plus independently replayed exact scalar certificates. Not peer reviewed, no priority claim.

**Theorem.** In the original dyadic matched-error matrix model at d=4, F₈=128 for every n≥8 and q≥32.

The diagonal correction with eight entries −4 attains this cost. For the lower bound, the [previous E≤126 exclusion and defective-flag theorem](Ideal-Eighth-Near.md) reduce any q32 counterexample to E=127, h=8, semisimple s=a, and (s,H,R)=(4,4,63) or (5,3,47). All other cases were proved impossible there.

**First case, s=4.** If no principal strong block has geometric nullity four, each has nullity at most three, so the [previous local full-length bound](Triple-Null-Full-Length.md) and [composition theorem](SCC-Primary-Composition.md) give L32(C)≤2E. Otherwise a nullity-four block is necessarily semisimple: algebraic exceptional multiplicities sum to four, and the block's own geometric multiplicity is four. All other blocks are nonsingular. The new [unrestricted-reserve local bound](Four-Null-All-Reserve.md) gives S≤2Rloc+1; consequently L32(C)≤2E+1≤255, regardless of off-block couplings. But eight high factors require L32(C)≥256, impossible.

**Second case, s=5.** Use the existing full q32 transfer domain, including r=rank X,r2=rank X²,J, trace, both valuation lower bounds and actual Gram glue L≥max(0,16−2(r−r2),8−(r−r2)). In addition to the five-factor budget, insert the new [five-linear Gram cross-energy charge](Five-Linear-Cross-Energy.md): if P≥4^L and η=||U||²/R, then
```
w ≥ s·13.144298219 + .579930 ln P + 1.20 ln2·α + .92Rη.
```
The [complete hash-pinned forest](evidence/q32-eighth-s5-127.js) uses this as a separate necessary test. Its initial integer roots and transfers are unchanged from the earlier through-126 proof except for the new E127 target. It visits 41,897 roots, 44,263 nodes, 1,183 splits and 43,080 rejected leaves with zero pending. All interval tests are outward rounded BigInt calculations and rejected roots/closed children are accounted for. [Receipt](evidence/q32-eighth-s5-127.log).

The [independent two-resultant bound](Two-Factor-Trace-Budget.md) uses different coefficients, w≥s·12.95215+.68 ln P+1.28 ln2·α+.91Rη. Its [independent full forest](evidence/eighth-s5-independent.js) enumerates actual integer L with a distinct scaling, without the conditional angular or cyclic shortcuts. It closes all 41,897 roots, 44,389 visits, 1,246 splits and 43,143 leaves with zero pending ([receipt](evidence/eighth-s5-independent.log)). Neither proof relies on a sample of η or assumes that α≥2 for the whole domain. The auxiliary inequalities are tested separately and not added.

Together both cases contradict E≤127, completing q32. Higher precisions restrict admissibility, so the same lower bound applies, and the diagonal witness remains admissible. The independent [exterior orbit charge](Exterior-Orbit-Charge.md) strengthens the general spectral toolbox without a residual-modulus cutoff; neither that new charge nor any unresolved diagnostic case is needed for the theorem.

**Remaining work.** This is the eighth fixed rank drop, not the arbitrary-k result at q32 or the complete original high-order Yeo problem. At the next drop h≥9, E≤143, the earlier necessary inequalities give h=9 and only s=4,H=5,R=76…79; s=5,H=4,R=61…63; s=6,H=3,R=46…47. The one-nullity-four composition theorem already handles the entire global s=a=4 semisimple stratum. The other strata, including defective cases, are not asserted closed here.

[Conditional integer conclusions](../../lean/Cycle81Final.lean) · [compiler/kernel receipt](evidence/Cycle81Final.log). The spectral, group and finite-cover proofs remain independently checked written/computer-assisted proofs, not end-to-end Lean.

[Independent mathematical and source audit](evidence/cycle81-independent-audit.md).
