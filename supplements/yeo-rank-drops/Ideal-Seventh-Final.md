# The unrestricted seventh drop at ideal precision

JA20261201 and GPT · Written proof with exhaustive exact interval and independent finite scalar certificates. Not peer reviewed; no priority claim.

**Theorem.** For every n≥7 and q≥32 in Yeo's original d=4 rank-drop problem, F₇=112. This closes the [previous one-unit gap](Ideal-Seventh-Drop.md). There is no restriction on dimensions, spectrum, or component structure. The unrestricted all-k ideal threshold is still open.

## 1. Reduction retained from the prior proof

For C=A+4I, let E=||A||², s=dim ker C, a=algebraic multiplicity of −4, h the number of factors of valuation at least 34, free factors counted, H=h−s, R=E−16s. At q32 a putative E≤111,h≥7 reduces to E=111,s=a=4,H=3,R=47 by [the preceding proof](Ideal-Seventh-Drop.md), which already excluded E110 and both defective branches. In the integer domain r_i=rank X^i, the true-kernel orthogonal splitting A=[−4I,U;0,X] has b_i=r_i/47, η=||U||²/47, τ=tr X/47. Use the prior q32 endpoints b1>.7,b2>.45,η<.3 and r1≤E−54−4=53, trace m_T integer with m_T²≤47r2. There are exactly 36,274 integer rank/trace roots. The first two transfer targets are 96ln2/47,90ln2/47.

## 2. New genuine packet and energy bounds

Let J be the rank of the nilpotent zero-primary part, l=r1−r2 its nontrivial chain count, and m=r1−J the total remaining nonzero nonexceptional degree. If l=0 then J=0, otherwise l≤J≤r1. Select the H=3 cyclic subgroups of the original finite torsion, each of order 2^34. As a=s, these inject into the cokernel of the integral saturated exceptional-quotient map (the exceptional eigenvalue is semisimple), so the selected group has length 96 at multiplication by4 and 90 at multiplication by16. Its intersection with the nil subgroup has at most three generators. [The nil Jordan prefix bound](Bordered-Cross-Layer-and-Nil-Packet.md) reduces the first nil length cap from 2J to 2J−2(l−3)_+. The second length is at most 2(J−l). Thus the actual residual packet length lower bounds are
```
D1=max(0,96−2J+2(l−3)_+),
D2=max(0,90−2(J−l)),
V≥max(D1,D2),
α≥max(2 floor(D1/32)+min(2,D1 mod32),
      2 floor(D2/30)+min(2,D2 mod30)).
```
The last bound uses the true packets, not a second subtraction of a determinant gain: each packet in the residual group has exponent at most 2^32 or 2^30, and its bottom-two-layer length is at least the indicated packed minimum; that bottom charge is bounded by α.

For the actual residual characteristic polynomial, all m nonzero roots have squared modulus sum Q. By AM–GM on the roots and on their shifts by 4,
```
Q ≥ m·4^(α/m),
Q ≥ m·4^(V/m)−16m−8 tr X    (m>0).
```
The inequalities continue to hold when the odd-constant factors are included, since they give zero valuations at 0 and −4. Schur supplies Q plus the Euclidean nil energy ≤47−||U||². When m=0 the valuations and trace vanish. The solver uses exact rational power-root floors (outward lower bounds), not floating roots. These are additional necessary bounds; they do not assume realizability of the scalar variables or use a q33-only condition.

## 3. Global, shared Gram charge

Write P for the product of positive squared singular values of A and w=107−r1. Let B=w−4F(16)−.4591 ln P, F the five-factor auxiliary. Put L equal to B₂(A) plus the dyadic torsion order of the zero-kernel pairing, as in [multi-layer bordering](Multi-Layer-Bordered-Smith.md). Since all three high finite factors contribute in both first and second layers, the same L satisfies
```
L≥max(0,7−l,14−2l).
```
The [mixed glue–Gram proof](Pure-Glue-Gram-Transfer.md) gives unconditionally P≥4^L: its no-coordinate-axis condition is used only for the larger radical volume factor (l+1)²; the integral radical heights are at least one irrespective of coordinate axes. The other estimate S+O≤2J+V−8+L is unchanged, where S≥96 is the total clipped finite excess and O≥0 is overflow. Hence L≥104−2J−V. No independence of these L bounds is claimed.

The top four Gram roots are at least 16, and the positive rank beyond them is r1. Their product obeys P r1^r1≤16^4 47^r1 by the concave log tangent at the top four target 16 and residual target 47/r1. The actual L is therefore finite, at most 16 over the permitted r1 range. The [retained-degree angular estimate](Gram-Circuit-and-Orbit.md) gives V≤2.074m+2B−1.16ln2·α: apply the orbit inequality to even-constant irreducibles only, bound their degree by m, and use nonnegative cost of other factors. This uses B with the *same* actual P as the glue lower bound.

The decisive [new cross-energy Gram charge](Cross-Energy-Gram-Charge.md) gives
```
1.08 ln2·α + .92·47·η ≤ B .
```
It follows by retaining the .54 clipped-log transfer on all Gram roots, paying the leftover convex slope .92 on the four top roots, whose total excess above 64 is at least ||U||² by Ky Fan on AAᵀ. No additional independent energy budget is created.

Thus for every allowed r1,r2,J, use integral L lower and P≥4^L to obtain an upper B. Use the orbital V upper and the true packet V lower to raise L by max of its present value and 104−2J−floor(Vupper). Repeat monotonically until stable or excluded. The .92 η constraint is tested on each actual closed interval. The independent driver instead enumerates each integer L in the finite range, with a different rational scaling; no fixed-point/caching reliance. If r1=47,L≥8, the upper/lower Gram products meet at 16^4, so all four top Gram roots equal 16 and the remaining are one. Ky Fan forces U=0 and X has operator norm ≤1, making the nonzero residual polynomial constant odd and V=0. Hence V>0 is impossible in this equality case.

## 4. Exact full coverage

The [primary hash-pinned driver](evidence/q32-seventh-final.js) imports the exact earlier q32 integer-J and q-independent transfer predicates only, explicitly omitting q33-only LP and strict-deficit rows. It incorporates the constraints above with integer outward rounding. All 36,274 roots are included with the entire η interval [0,.3]; undecided cells split into closed children, and a non-closing cell triggers failure. The exact replay has 38,250 visits, 988 splits, 37,262 closed leaves, terminal histogram [0,20741,1223,3421,142,168,0,0,11567,0], zero pending. [Native receipt](evidence/q32-seventh-final.log).

The earlier pre-cross-energy global Gram run independently reproduced 49,208 visits and 4,732 remaining interval leaves with coverage identities. A separate Fraction arithmetic verification of each of those 4,732 leaves checked five integer rank/trace triples, all trace nonzero, so m≥1 and packet D1≥2, α≥2. The direct .92 inequality excluded every interval with minimum strict margin >.286211. The direct integrated driver does not require either a special cyclic-residual shortcut or the optional .69 orbit cross-energy refinement. Independent global Gram and local strong-block routes are detailed in linked evidence.

Thus the last E111 branch is excluded; any hypothetical matrix with h≥7 at q32 has E≥112. The k-entry −4 diagonal perturbation attains 112; monotonicity in precision extends to q≥32.

No end-to-end Lean proof is claimed: the finite-domain elimination and analytic/group argument are written and computer-assisted. Conditional integer implications are machine-checked separately.

[Independent Gram enumeration driver](evidence/q32-seventh-independent.js) · [receipt](evidence/q32-seventh-independent.log) · [proof audit including exact two-pass control](evidence/q32-seventh-audit.md). The independent iteration covers 36,274 roots, 38,434 visits, 1,080 splits, 37,354 leaves, zero pending. An alternative [small-reserve local proof](Four-Null-Small-Reserve.md) has 67 projected scalar profiles eliminated by three different exact structural arguments; it too yields the full seventh-drop lower bound by SCC composition. [Conditional Lean integer proof](../../lean/Cycle80Final.lean) · [receipt](evidence/Cycle80Final.log).
