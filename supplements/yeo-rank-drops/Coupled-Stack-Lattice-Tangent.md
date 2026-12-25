# Coupled stack upper and lattice lower using shared rank/energy displacements

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Exact analytic/code optimization, independently audited. This is not a complete q33 proof.

## 1. Three affine upper models for raw stacked F
Retain exact stack F_j(b,η,τ_hi;L) and midpoint (b0,η0), fixed L>0, from [the previous concavity tangent](Coupled-Stack-Concavity-Tangent.md). Existing proof shows separate concavity in b,η, monotonicity in τ. Existing order: b tangent at fixed η, then η tangent at fixed b0, yielding
 F ≤ F0 + F_b(b0,η)(b−b0)+F_η(b0,η0)(η−η0).
Reverse order is equally valid:
 F ≤ F0 + F_b(b0,η0)(b−b0)+F_η(b,η0)(η−η0).
Both use outward interval derivative slopes and signed displacement products. Can retain both; each bounds actual F. The code uses existing exact derivative expressions and explicit radicand positivity over paths.

Optional third model: verify joint concavity on whole rectangle by interval negative-semidefinite Hessian. Let A=1−η,K=8τ_hi+A,J=16b+K,P=√(A b J), G=P+η√b. c=(j+1)/2. Exact negative diagonal Hessian magnitudes for fixed L are
 −F_bb = c/b + [A²K²/(4P³)+η/(4b^(3/2))]/L,
 −F_ηη = j b/(2A²) + [b²(16b+8τ_hi)²/(4P³)]/L.
The cross derivative is F_bη=8Euler/L²−j/(2A)+(P_bη+1/(2√b))/L, where
 P_bη=−[J+A+16b(1−A/J)]/(4P).
To derive latter, radicand R=A b J has R_b=A(J+16b), R_η=−b(J+A), R_bη=−(J+16b+A). Substitute P_bη=R_bη/(2P)−R_b R_η/(4P³), cancel A b=P²/J and expand. The two diagonal radical second derivatives as proven earlier. If exact outward interval negative-diagonal lower bounds hbb_lo,hee_lo positive and their product≥max(|F_bη_lo|,|F_bη_hi|)², Hessian is negative semidefinite everywhere, so joint F tangent at (b0,η0) valid. Use exact integer comparison of scale-S squared values. If failed, do not assume joint concavity; retain earlier two separate models. All positivity guards are explicit. This optional third model alone (with reverse order min) produced almost no visit improvement on tested narrow subregions, so main gain below arises from coupling with D.

## 2. Subtract lattice LOWER before bounding shared displacements
Existing raw upper−lattice lower treats b and η independently in each term, losing cancellations (both F and D rise with b). Suppose exact actual D_j≥ affine tangent D0+D_b(b−b0)+D_η(η−η0), with coefficients outward enclosed. For any of §1 affine F upper models, exact
 F−D_j ≤ F0−D0 +(F_b−D_b)(b−b0)+(F_η−D_η)(η−η0).
Compute slope differences first, then interval multiply with signed displacements. Take min across all model/affine lower choices. This bounds already corrected transfer log, NOT raw U_j. Do not subtract D again or replace rawU1 in later inequalities that need raw bound.

Direct lower family already used in directLower(b,e,cap=1):
 (a) D_j≥ln2(b−1) (for b<1 also true by D_j≥0);
 (b) D_j≥.5 b ln b (for b<1 true by nonnegativity), convex so lower tangent at b0: D0=.5 b0 ln b0, D_b=.5(ln b0+1);
 (c) D_j≥b(1−ln Ld)−1/Ld−8Eulerη/Ld² for any fixed positive Ld in existing grid (stacked direct lattice lower). Use exactly same grid and Euler upper constant. This is affine globally in b,η.
Combine min of coupled direct upper with old corrected U1=rawU1−D1, U2=rawU2−D2. Preserve rawU1/rawU2 original fUTan; existing correlation iteration only decreases corrected U, so no other change necessary.

## 3. Coupled split-KL lattice lower with b1,b2
Existing splitDL1 lower based on top-r2 A Gram energy fraction conditional u_min: if p=b2/b1≤pmax<qlo=(1−η_hi)u_min<1, actual D1≥.5 b1 ln b1+.5 b1 KL(p||qlo), because actual top energy fraction q≥qlo and KL increases with q for q≥p. Exact pmax and qlo are same old outward arithmetic. u_min from valid U2 upper and requisite second power threshold, no change in this logic.
Function b1 KL(b2/b1||qlo) jointly convex in b1,b2 on 0<b2<b1 (relative entropy perspective). At midpoint b10,b20 with p0=b20/b10∈(0,1), total lower tangent has
 D0=.5 b10 [ln b10+KL(p0||qlo)],
 D_b1=.5[ln b10+1+ln((1−p0)/(1−qlo))],
 D_b2=.5 ln[p0(1−qlo)/((1−p0)qlo)].
Thus exact coupled upper F1−D1 ≤ F0−D0+(F_b1−D_b1)Δb1+F_eta Δη−D_b2 Δb2. Interval-evaluate logs and slope differences; p0 may be rational not exact mesh, use outward. This is independently valid for actual p,q, not summing with direct family. Use min(old rawU1−d1, coupled split upper) within each existing monotone correction round. No new power or entropy correction; do not double subtract D1.

## 4. Exact diagnostics
The base checker uses the published strong12 plus concavity tangent and coupled rank propagation. Seven explicit small local rectangles are tested in the [standalone diagnostic replay](evidence/q33-coupled-stack-lattice-diagnostic.js), with [base](evidence/q33-coupled-stack-lattice-base.json) and [enhanced](evidence/q33-coupled-stack-lattice-enhanced.json) native receipts.
 root4 383→121; root5 133→47; root6 121→51; root7 153→109; root8 149→127; root9 35→17; root10 39→31. Replay with arguments `base` and `coupled` separately. These are local diagnostic boxes and not a global domain theorem.
Raw proof-bearing receipts:
```json
[{"i":6,"mod":false,"count":121,"left":0,"hist":[0,56,0,0,0,0,0,0,5,0]},{"i":6,"mod":true,"count":51,"left":0,"hist":[0,26,0,0,0,0,0,0,0,0]},{"i":7,"mod":false,"count":153,"left":0,"hist":[0,22,0,0,0,0,0,0,55,0]},{"i":7,"mod":true,"count":109,"left":0,"hist":[0,28,0,0,0,0,0,0,27,0]},{"i":8,"mod":false,"count":149,"left":0,"hist":[0,24,0,0,0,0,0,0,51,0]},{"i":8,"mod":true,"count":127,"left":0,"hist":[0,28,0,0,0,0,0,0,36,0]},{"i":9,"mod":false,"count":35,"left":0,"hist":[0,18,0,0,0,0,0,0,0,0]},{"i":9,"mod":true,"count":17,"left":0,"hist":[0,9,0,0,0,0,0,0,0,0]},{"i":10,"mod":false,"count":39,"left":0,"hist":[0,12,0,0,0,0,0,0,8,0]},{"i":10,"mod":true,"count":31,"left":0,"hist":[0,10,0,0,0,0,0,0,6,0]},{"i":4,"mod":false,"count":383,"left":0,"hist":[0,139,0,0,0,0,0,0,53,0]},{"i":4,"mod":true,"count":121,"left":0,"hist":[0,53,0,0,0,0,0,0,8,0]},{"i":5,"mod":false,"count":133,"left":0,"hist":[0,67,0,0,0,0,0,0,0,0]},{"i":5,"mod":true,"count":47,"left":0,"hist":[0,24,0,0,0,0,0,0,0,0]}]
```
All local forests zero pending. These are meaningful independent reductions, NOT coverage of whole central region despite sampled roots. Reverse+joint raw tangent alone had identical counts on most narrow roots, root4 383→375 only. Coupled lattice subtraction is the material improvement.
