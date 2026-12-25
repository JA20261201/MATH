# Rank-sensitive affine projection overlap

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

New sharpening of the trace overlap in the projection-angle leverage theorem, useful with only b1,b2 outer variables (and no b3). Let W_t=im X^t, Z=ker X, E=Z⊥, p0=rank U0/R where U0=U|Z, ell=b_t−b_{t+1} and a_t=−ln vol(L_t)/R, L_t the active projection W_t⊖(W_t∩Z)→(I−P_Z)W_t. Define m_t=tr(P_F P_{W_t})/R where F is the positive singular support of U0ᵀU0 in Z. Then rank F=p0R.

The nonzero eigenvalues of P_Z P_{W_t}P_Z are the same as those of P_{W_t}P_ZP_{W_t} on W_t: squared singulars of P_Z|W_t. On intersection W_t∩Z there are ell R eigenvalues equal to 1. On its orthogonal complement in W_t, the restricted Gram is I−L_tᵀ L_t, so remaining eigenvalues are 1−s_i² for positive s_i≤1. Any extra dimensions of Z contribute zeros. (The block orthogonality follows since P_Z sends vectors of W_t∩Z identically, and active W_t vectors are orthogonal to them.)

By Ky Fan, m_t is bounded by sum of the p0R largest eigenvalues of this PSD operator, divided by R. If p0≤ell this gives m_t≤p0. Otherwise put k=p0−ell>0. At most kR active deviations 1−s_i² contribute, padding zero deviations if needed. Write x_i=−ln s_i²≥0; their total≤2 a_t R. Since 1−e^(−x) is increasing concave, Jensen gives
```math
 \boxed{m_t\le \ell+k(1-\exp(-2a_t/k))\quad(p_0>\ell).} \tag{1}
```
This improves the previous ell+2a_t trace bound, especially when a_t is large relative to p0−ell.

For arbitrary fixed t0≥0, tangent 1−exp(−2x)≤C+2exp(−2t0)x where C=1−(1+2t0)exp(−2t0)∈[0,1]. Thus the globally valid affine resource is
```math
 \boxed{m_t\le(1-C)\ell+C p_0+2e^{-2t_0}a_t.} \tag{2}
```
When p0≤ell, RHS≥p0, so still safe. No division by inner rank and no extra outer coordinate. Insert (2) with its nonnegative coefficient into the existing affine skew-log leverage inequality. At t=1 only b1,b2 and a1 needed. Use any rational t0 with outward exponential evaluation; no optimization claim.

## Synthetic strictness diagnostic

To illustrate numerical gain (not actual matrix or q34 witness), take ell=.03,p0=.07,a1=.025. Then previous trace cap .08 (or min p0=.07) is improved by t0=.5: C=1−2/e, RHS=.03(2/e)+.07(1−2/e)+.05/e=.07−.03/e≈.0589636, a strict gain >.011 against even the previous min. Exact inequality can use e<3 to give gain=.03/e>.01. The phenomenon is large when the angle cap is comparable with p0−ell; at very small a1 it may be marginal. No full-domain threshold assertion.

## Independent raw angle resource

For t=1 one can bound a1 even without the nested discriminant propagation: the first quotient factor X:V/Z2→W1/(W1∩Z1) has rank r2 and singulars bounded by top r2 global X, by restriction/projection. Second factor X on active W1 equals X|E1 times projection L1. Therefore vol(X²)≤vol_top,r2(X)^2 exp(−R a1). In an unfiltered second-transfer upper U2 containing baseline normalized b2 ln(A0/b2), this gives
req2≤U2−b2 ln(A0/b2)+2 Htop2−a1,
where Htop2 is normalized logarithm (not doubled) of upper top-r2 global X volume; dropping integer kernel determinant D2≥1 is safe. Hence a1≤U2−req2 because 2Htop2≤b2 ln(A0/b2). This bound is independent alternative to the sharper nested angle row when available.
