# Affine-shift stack tangent for direct log-deficit cancellation

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This replaces only a bound evaluation, not the underlying logarithmic-deficit theorem. Let U_j=S_j+jHuni_j be any raw unfiltered stack bound with S_j upper to the actual normalized stack volume. The direct log-deficit inequality from [nonzero-spectrum cancellation](Active-Log-Deficit-Nonzero-Spectrum.md) gives
 b_j−theta_j+2c_s V ≤ P[deltaRaw_j−jHuni_j+(j−1)Htop_j],
 P=a_s−c_s+b_s=3/4.
Instead of separately bounding U_j and Huni_j, the RHS is a stack-only expression:
 P[S_j−req_j+(j−1)Htop_j].
For fixed artificial top-energy fraction u>0, u≤1, actual theta_j≤A0*u+eta=u+(1−u)eta, Htop_j≤Huni_j+(b_j/2)ln u. Thus
 z_j≥[C_norm+P req_j−P W]/k_norm,
 C_norm=2c_s ln2/8, k_norm=8c_s ln2/q_j at d4,
 W bounds S_j+(j−1)Huni_j+(j−1)(b_j/2)ln u−b_j/P+[u+(1−u)eta]/P.
Here S_j is the stack on its rank-r_j image W_j; its upper formula depends only on b_j,eta,tau, not the power number. Therefore the audited raw fU/fUTan formula with power parameter j−1 bounds S_j+(j−1)Huni_j (including j=1 -> parameter0 stack alone). Indeed the derivation used a separate stack upper then j uniform X-power factors; at power parameter0 just omit that product. This does not require actual transfer j=0, only raw stack bound for the domain W_j.

W is exactly fU_(j−1) plus affine shifts
  bs=−4/3+(j−1)ln(u)/2,
  es=(4/3)(1−u),
  cs=(4/3)u.
Use the previous independently audited fUTan at power parameter j−1 with the same fixed-L midpoint anchor, and add bs*b0+es*eta0+cs to F0, bs to F_b at b0 over eta interval, es to F_eta at midpoint. Separate concavity unchanged by affine terms. The logarithmic b shift is a fixed exact scalar for fixed u, enclosed outward. All signed derivatives/displacements use full interval arithmetic. Fallback on bad radicand becomes old fU + outward affine shift, min of valid uppers safe. No dependence eliminated by falsely treating u as actual; u is independently certified upper.

For j1 use u=1, so W is stack−4b1/3+4/3. For j2 use certified ucap, add ell lower to z_j lower to obtain j0 lower. Take max of old independent lower and new lower. This avoids correlation loss both from Huni subtraction and separate b_j−theta evaluation. All other LP predicates identical.

Exact diagnostics at outer points with ±.003 boxes (scale1e9), old log-deficit j0 lower -> new affine correlation lower:
 [1.04,.97,.04,.1]: .843956804 -> .871547690;
 [1.03,.96,.04,.09]: .832700618 -> .860434831;
 [1,.94,.05,.08]: .741415244 -> .769836021.
At ±.005 boxes improvement ~.046. These boxes are still not independently all pruned; this is an exact stronger bound, not coverage. At exact point bounds agree within fixed-point interval rounding. No old native proof mixed with new predicates.


## Independent direct endpoint B
The log-deficit theorem's (B) Q_j≤2P L_j also combines directly with L_j≤δraw_j+j(Htop_j−Huni_j) from actual transfer and outer-power top volume. Thus Q_j≤2P[δraw_j+j(b_j/2)ln u]. This is a separate necessary inequality from (C); take the minimum RHS, no double charge. Its affine correlated version uses fUTanAff power parameter j, bShift=−2/3+j ln u/2, eShift=(2/3)(1−u), constShift=(2/3)u, and numerator const+1.5 req−1.5 W. Add the resulting lower z_j and ell correction via max with prior lower. The [optional exact source](evidence/q33-log-deficit-affine-endpoint-source.js) contains this endpoint bound and its earlier affine version. Independent source and mathematical audits passed. This source is an exploratory checker with a finite cap; an unfinished run is not a certificate.
