# Positive near-reducing coupling class at q33 (all dimensions)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete computer-assisted class theorem, independently audited. Let d=4,q=33,C=4I+A,A integral square, E=||A||², h count Smith factors divisible by 2^35 including zero, s=dim ker C, a algebraic multiplicity −4. In orthogonal kernel split A=[−4I,U;0,X], R=E−16s. Suppose, for R>0,
 κ=rank U/R≤1/1000, η=||U||²/R≤1/1000.
Then E≥16h. This is dimension-independent: the two normalized bounds allow positive cross rank and energy and impose no extra hypothesis on algebraic −4 defect. Higher q follows from monotonicity. Exact hosted source [standalone source](evidence/q33-near-reducing-kg001.js) and receipt [hosted receipt](evidence/q33-near-reducing-kg001-hosted.json), native replay and independent source audit passed. No claim for tolerance .01, no full q33 or q32 assertion.

## 1. Lower actual X log volumes

For R=0, U=X=0, C²=4C gives h=s and done. Otherwise suppose E<16h. Then h>a and R>0 as usual; g=(a−s)/R≥0 is not independently bounded. The reducing subspace K∩ker Uᵀ of dimension s−rank U is common to A,Aᵀ and all powers, so the Gram exact multiplicity u_j of d^{2j} in (A^j)ᵀA^j obeys s−u_j≤rank U. The [all-power pdet Schur identity](All-Power-X-Pseudodeterminant.md) gives for lambda_j=ln vol(X^j)/R
 2lambda_j≥−2j κ ln4−ln det(I+T_jT_jᵀ)/R.
At j=1 the graph error ≤η0/16 (T1=U0/4), hence −lambda_1≤κ ln4+η/32.
At j=2, T2=(−4U+UX)|ker X²/16. By PSD Cauchy and logdet subadditivity, the graph error ≤sum logdet of 2UUᵀ/16 and 2UXXᵀUᵀ/256. First bounded by 2ηR/16. For second use exterior weak log-majorization of UX by ordered singular products, convex log sum, ln(1+z)≤sqrt z (elementary derivative), and Cauchy:
 ln det(I+2UXXᵀUᵀ/256) ≤ (sqrt2/16) Σ_i σ_i(U)σ_i(X) ≤ R sqrt(2η(1−η))/16.
Thus −lambda_2≤2κ ln4+η/16+sqrt(2η)/32.
Under κ,η≤.001, outward analytic checks in standalone source verify
 −lambda_1≤e1=.001418,    −lambda_2≤e2=.004234.
These hold without a bound on matrix dimension, without assuming X integral, and without identifying m_j across powers.

## 2. Nil deficit and analytic high rank cutoff

Write η0=||U|ker X||²/R, ηE=η−η0, j0=rank N/R and v0=||N||²/R for original X zero-primary N. The independently audited [original-vs-X nil bridge](Q33-Nil-Energy-Deficit.md) proves original nil row energy ≥R(v0+η0), and original nil rank J=R j0. The q33 norm-aware criterion therefore yields strict necessary
 928j0−850(v0+η0)>107(1−16g)
for any below-plateau candidate. Moreover j0−v0>(1−16g)/32 by the weaker norm-aware criterion: if J−E0≤R′/32 where R′=E−16a=R(1−16g), then X_spectral+J≤R′+R′/32 and the norm-aware energy coefficients c≤B*=928/400 give required 16H′≤R′ since B*·33/32=957/400. As E0≥R(v0+η0)≥Rv0, a counterexample requires j0−v0>(1−16g)/32. These are the same independently audited structural nil-deficit and bridge criteria, no assumption a=s.

The independently audited [signed Schur deficit row](Q33-Signed-Schur-Nil-Deficit.md) (C) with c=1.5 (epsilon=1/8) gives
 1.5(j0−v0)+2.6 lambda_1 ≤1−η−b1 + .65[t_m ln15+η0/15+Jpers(κ_E,16ηE/225)] + (5.2/15)ηE.
Here t_m=(s−u_1)/R≤κ, Jpers≤16ηE/225. Since η≥0, replace 1−η by1. Both cross-energy coefficients .65/15 and .65·16/225+5.2/15 are less than .393; use total η. With lambda_1≥−e1, exact source checks
 2.6 e1 + .65·.001 ln15 + .393·.001 < eC=.005842.
Consequently j0≤v0+(1−b1+eC)/1.5.

The previously audited full Gram algebraic-defect rank-surplus bound gives
 b1−1+13.186 g ≤1.814 κ ≤.001814.                 (G)
For completeness this bound covers both effective Gram multiplicity regimes. If u_1<s, strip all u_1 exact Gram roots16 and zero roots. The residual monic integral positive-root polynomial has trace-degree 15(s−u_1)+R−r1, and by exterior eigenvalue product the top a−u_1 roots have product≥16^(a−u_1). The audited three-log scalar tangent/Jensen gives at least (15−c_d)(a−u_1) summed surplus, where c_d=2.617ln2<1.814. Rearrange and use s−u_1≤rank U. If u_1≥s, strip exactly s exact roots16 and zeros, giving trace-degree R−r1 and top a−s residual product≥16^(a−s), so the same argument gives the stronger b1−1+13.186g≤0. No semisimplicity needed.

Let δ=1−b1. By (G), the necessary nil deficit lower satisfies (1−16g)/32≥1/32−(δ+.001814)/26.372. If b1≥.962 then δ≤.038. The difference
 [1/32−(δ+.001814)/26.372]−(δ+.005842)/1.5
is decreasing in δ, hence it is at least its strictly positive value at δ=.038 (exact outward check in source). Thus the signed upper contradicts the necessary nil deficit, and every remaining candidate has b1<.962. This argument does not require c=1.55 or any extra assumption on g.

## 3. Remaining domain, entropy caps and exact source

Previously audited q33 low cutoffs b1>.7,b2>.45 hold. Since b2≤b1<.962 and trace squared≤(1−η)b2<1, root [.7,.962] × [.45,.962] × [0,.001] × [−1,1] covers all remaining candidates. The source uses this single fresh closed root, no previous prefix/continuation.

Use original q33 corrected raw transfer U1,U2 upper and all determinant-adaptive checks intact. After raw transfer tests, independent lambda_1≥−e1 and lambda_2≥−e2 imply upper budgets on the same actual quotient-chain entropy losses:
 SL1=(b1/2)ln((1−η)/b1)+e1,
 SL2=b2 ln((1−η)/b2)+e2.
For j2 the subsequent top-energy correction b2 ln u2 is retained, as in reducing-kernel proof. Negative slack upper directly contradicts these determinant lower/upper bounds. Replace U_j only for subsequent entropy/umin/uUpper/Pinsker cheap dual by min(U_j,REQ_j+SL_j). These are virtual entropy caps, not newly claimed unfiltered transfer volume uppers. Independent filtered fF and raw determinant loop unchanged.

The source extends the audited reducing-kernel source by the root, the positive allowances above and line j0≤v0+(1−b1+eC)/1.5, replacing g≤0 by the actual Gram bound (G). It retains FM constraints j0−v0≥(1−16g)/32 and 928j0−850v0≥107(1−16g), safely weakened from strict and with η0 dropped. Fixed-scale rows after substitution of j0 upper aa·v+bb are [−S/2,S−aa,bb−S/32] and [−1712 S,850 S−928 aa,928 bb−107 S]; the g upper is [13.186 S,0,S−b1_lo+.001814 S], using exact rational coefficient/outward RHS. No other predicates change. Outward interval upper used for entropy slacks and line intercept; exact rational prechecks verify analytic constants.

## 4. Receipt and scope

Final hosted V8 replay, exact assertions:
{"count":877,"hist":[0,134,0,0,14,0,107,0,184,0],"left":0,"steps":438,"cache":11967,"pending":[]}
439 closed leaves, 438 splits, visits=877, zero pending/fail. Native replay and independent source/proof audit passed; all exact fields match. Therefore the low root plus analytic b1≥.962 exclusion proves q33 saturation throughout the stated normalized small-energy and small-cross-rank class, with no separate restriction on algebraic −4 defect. The .01 exploratory run was stopped without conclusion; do not claim a larger tolerance. No end-to-end Lean or unrestricted q33 claim.

Replay with `node evidence/q33-near-reducing-kg001.js`. Source SHA-256 `12de3beaee9b4b5b0efcf2fe4c9c9cb0d54a8ab91bfaf8400af3057acb69d7f3`.
