# Affine projection-angle leverage for coherent LP

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

An independently audited alternative formulation of the [projection-angle leverage theorem](Projection-Angle-Leverage.md). Valid necessary resources for all powers. No full q34 claim. The goal is to keep all angle, cross-energy and stack bounds in a joint linear program for fixed outer intervals, without dividing by p0 or introducing additional outer subdivision dimensions.

## Weighted skew log determinant

Let K=ker(dI+A), X,U as in the orthogonal K and K-perpendicular split, Z1=ker X and Q its orthogonal projection. Put U0=U|Z1, p0=rank U0/R, eta0=||U0||_F²/R, L1=ln D1/R. The existing skew-volume theorem gives
```math
 -2L_1\le R^{-1}\sum_{i=1}^{p_0R}\ln x_i,
```
where x_i are the positive squared singular values of U0. Let q_i be an orthonormal eigenbasis for these positive values. For W_t=im X^t, set
```math
 m_t=R^{-1}\sum_i\langle q_i,P_{W_t}q_i\rangle,\quad
 c_t=\|U_0 QP_{W_t}\|_F^2/R.
```
Then c_t=R^{-1}Σ_i w_i x_i and m_t=R^{-1}Σ_i w_i, with 0≤w_i≤1. In particular 0≤c_t≤eta0 and 0≤m_t≤p0. The projection-angle identity gives m_t≤ell_{t+1}+2a_t, where ell_{t+1}=b_t−b_{t+1}, and a_t=−ln vol(projection active W_t→E)/R≥0. The overlap is no larger than the full trace on Z1; the identity is exactly the existing projection-angle lemma.

Choose arbitrary real constants 0<λ≤μ. From ln x≤λx−1−ln λ (and similarly μ), convexly combine with weights w_i and 1−w_i and sum:
```math
 -2L_1\le
 \lambda c_t+\mu(\eta_0-c_t)
 -m_t(1+\ln\lambda)-(p_0-m_t)(1+\ln\mu).
```
Since ln(μ/λ)≥0, substitute the upper m_t≤ell+2a_t, giving
```math
 \boxed{(\mu-\lambda)c_t
 \le2L_1+\mu\eta_0-p_0(1+\ln\mu)
       +(\ell_{t+1}+2a_t)\ln(\mu/\lambda).}
 \tag{A}
```
If p0=0 all sums are empty, c_t=eta0=0 and (A) remains valid. Thus no division by p0, no Pinsker square root, and no artificial choice of geometry. Arbitrary positive rational λ≤μ give exact affine necessary inequalities for actual c_t,a_t. Approximate entropy maximizers can suggest λ,μ (e.g. λ=m/c and μ=(p0−m)/(eta0−c) when defined and ordered), but no numerical optimum is used.

## Actual cross-energy and graph transfer as affine resources

Let w_t=||U|W_t||²/R. Existing orthogonal projection splitting plus the triangle inequality gives
```math
 w_t\le(\sqrt{c_t}+\sqrt{\eta-\eta_0})^2.
```
Thus for any κ>0, Young's inequality yields
```math
 \boxed{w_t\le(1+\kappa)c_t+(1+1/\kappa)(\eta-\eta_0).}\tag{B}
```
Also 0≤c_t≤eta0, 0≤w_t≤eta, c_{t+1}≤c_t, w_{t+1}≤w_t, as W_{t+1}⊂W_t.

The audited graph-normalized stack with restricted U energy w≥||U|W_j||²/R has
```math
 S=\sqrt{A_0[d^2+(2d\tau+A_0)/b_j]}
       +\sqrt{(\eta-\eta_0)w/b_j}.
```
For any κ'>0,
```math
 S\le S_{\rm aff}:=\sqrt{A_0[d^2+(2d\tau+A_0)/b_j]}
       +\frac{\sqrt{1/b_j}}2[\kappa'(\eta-\eta_0)+w/\kappa'].
```
For arbitrary L>0, d=4, the previously established stack formula gives the affine upper
```math
 \boxed{U_j^{\rm aff}=\eta_0/32+b_j[\ln L+S_{\rm aff}/L-1+
 8e w/L^2-(j+1)\ln b_j/2+j\ln A_0/2].}\tag{C}
```
Use w=w_j when available or w=w_t for t≤j. The coefficients of w and eta0 are exact outward intervals for fixed outer box. The chosen λ,μ,κ,κ',L may be rational candidates optimized at any exploratory inner point. Every inequality is valid for all actual inner variables at these fixed choices.

## Angle upper remains affine with shared group resources

For t≥1, apply the independent nested determinant restoration at j=t+1, bounding its last restored factor by the top singular volume minus a_t. In normalized doubled log-volume notation, H_i are valid upper bounds on 2 ln vol(X|W_i)/R, Htop_j upper on 2 times top-r_j log-volume of X/R. This gives
```math
 \boxed{2a_t+2L_1-t\eta_0/16\le
 2(U^{\rm aff}_{t+1}-\mathrm{req}_{t+1})
 +2(b_1-b_{t+1})\ln d
 -(t+1)b_{t+1}\ln(A_0/b_{t+1})
 +\sum_{i=0}^{t-1}H_i+H^{\rm top}_{t+1}.}\tag{D}
```
Each H_i and Htop_j can be upper-bounded by the joint ordered singular-group tangent (choose zero nil multiplier for Htop), hence affine in the existing E0,u_i,v_i,j0. The angle variables a_t are shared; one can retain A,B,C,D simultaneously without iteration or circular proof: every actual matrix satisfies all these inequalities for every fixed set of legal multipliers. The same U_aff may independently replace the baseline raw U in each previously established unfiltered entropy/nested row. Do not add to or subtract twice the old graph upper; C is an alternative upper.

In the three-power program, add a1,a2,c1,c2,w1,w2 as nonnegative inner variables. Use w1 for the j1 stack, w2 for j2 and j3 stacks (W3⊂W2). For D at t1 use U2(w2), H0, Htop2; for t2 use U3(w2), H0,H1,Htop3. All are affine once rational multipliers and outer interval fixed. No new outer coordinates are needed, and robust Farkas box certificates can be applied with caps on inner variables. For a_t use D with any coarse raw U,H bounds and 0≤L1, e.g. a finite upper derived from the outer compact domain. This affine resource may be strictly stronger than earlier Pinsker/angle upper at some points; no numerical proof of strict general improvement is asserted.

Prototype `yeo-affine-angle-coherent-prototype.js` adds a1,a2,c1,c2,w1,w2, interval affine A–D, and adaptive graph replacements. Smoke run on the previous fixed old diagnostic used 288 rows then 364; exact Farkas PASS, but its 20 support rows are the existing graph/M1 proof (no new-angle support). Thus the smoke certifies only code execution consistency and the previous local exclusion, not any stronger region or general threshold. Prototype arithmetic/constraints require independent code audit before use as proof. Stop bounded cycle rather than broad sampling.

## Stronger affine complement-cross cancellation (spectral worker; independent algebra audit)

Let c=||U0 QP_W||²/R, e=||UE(I−Q)P_W||²/R, and ρ their Frobenius cross inner product/R. Then w=c+e+2ρ. The full cross inner product on V is zero (orthogonal input projections Q and I−Q), so the cross inner product on W-perpendicular is −ρ. Cauchy–Schwarz gives
```math
  |\rho|\le\min\{\sqrt{ce},\sqrt{(\eta_0-c)(\eta_E-e)}\},\qquad \eta_E=\eta-\eta_0.
```
For fixed u>0 and 0<v≤1, choose θ=u(1−v)/(u+v)∈[0,1]. Combine Young bounds 2ρ≤u c+e/u and 2ρ≤v(eta0−c)+(etaE−e)/v with weights θ and 1−θ. Adding c+e, the e coefficient vanishes exactly because 1+θ/u−(1−θ)/v=0. Thus
```math
 \boxed{w\le[1+\theta u-(1-\theta)v]\,c
 +(1-\theta)v\eta_0+(1-\theta)\eta_E/v.}\tag{B'}
```
The c coefficient is nonnegative (≥1−v), so any prior cap for c may also be substituted. All coefficients are rational at rational u,v, and this is an additional independent affine upper to B on the same actual restriction energy. Use their minimum, never sum penalties. Handles endpoints without division by actual energies. This is stricter than triangle for some parameters; no global q34 proof or new checker run. Independent audits confirmed the algebra; the resource is available for subsequent exact interval LP testing.
