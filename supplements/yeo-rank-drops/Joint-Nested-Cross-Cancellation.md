# Joint nested cross-energy cancellation and shared skew-log leverage

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary-mathematics necessary resources for simultaneous unfiltered stack caps. No unrestricted q34 theorem. This combines the projection-angle affine lemma on multiple nested image spaces without adding separate determinant losses.

## 1. Orthogonal input groups and common cross cancellation

Use U0=U|ker X, UE=U|(ker X)^⊥, Q=P_ker X, total normalized energies η0,ηE with η=η0+ηE. Let W2⊂W1 be nested image spaces im X²⊂im X. On ambient V define U^(0)=U0 Q and U^(E)=UE(I−Q), so <U^(0),U^(E)>_F=0 because their input supports are orthogonal. Let
```math
 c_i=\|U^{(0)}P_{W_i}\|_F^2/R,\qquad w_i=\|U P_{W_i}\|_F^2/R.
```
Partition V into D2=W2, D1=W1⊖W2, D0=W1^⊥. Set C_2=c_2, C_1=c_1−c_2, C_0=η0−c_1, E_i=||U^(E)P_{D_i}||²/R and ρ_i=<U^(0)P_{D_i}, U^(E)P_{D_i}>_F/R. These are actual nonnegative energies C_i,E_i≥0, Σ E_i=ηE, and Σ ρ_i=0 by full input orthogonality and orthogonal D decomposition. Cauchy–Schwarz |ρ_i|≤sqrt(C_i E_i), and w_2=C_2+E_2+2ρ_2, w_1=w_2+C_1+E_1+2ρ_1.

Fix arbitrary nonnegative weights a,b and let t_2=a+b,t_1=a,t_0=0. For any real γ and κ>max t_i, Young's inequality gives
```math
 2(t_i-\gamma)\rho_i\le \frac{(t_i-\gamma)^2}{\kappa-t_i} C_i+(\kappa-t_i)E_i.
```
Sum, use Σρ_i=0, and obtain the **joint affine bound**
```math
 \boxed{a w_1+b w_2
 \le \kappa\eta_E+\sum_{i=0}^2
 \left[t_i+\frac{(t_i-\gamma)^2}{\kappa-t_i}\right]C_i.} \tag{1}
```
All coefficients rational for fixed rational a,b,κ,γ. This includes single-space complement cancellation when one weight zero, and extends any nested sequence by orthogonal successive differences and corresponding weights. It is valid irrespective of signs of each individual ρ_i. No determinant or graph penalty has been double counted: this only constrains shared U restrictions. One may use in LP/Farkas with variables c1,c2,w1,w2. If these variables have only upper/lower bounds, do not substitute upper bounds into negative coefficients after expanding differences; retain C_i as nonnegative affine differences.

For exploratory choice of dual anchors at a fixed point, minimizing RHS over γ at fixed κ gives weighted mean γ=(Σ t_i C_i/(κ−t_i))/(Σ C_i/(κ−t_i)) if η0>0. Optimize κ separately if useful; any positive rational admissible κ and real γ gives a true inequality without requiring optimum. If η0=0 all C_i=0, take κ→max t_i or simply w_i≤ηE. No reliance on approximate optimization.

## 2. Why genuinely joint: comparison with single-space sharp envelope

For one nested space with c=C, let e=||UE(I−Q)P_W||²/R and ρ the cross contribution. Full cancellation gives ρ≤min(sqrt(c e),sqrt((η0−c)(ηE−e))). Over e∈[0,ηE], the caps cross at e*=ηE(1−c/η0) for η0>0. If c≤η0²/(η0+ηE), the first branch objective c+e+2sqrt(ce) increasing, and second branch c+e+2sqrt((η0−c)(ηE−e)) decreasing for e≥e*, because its derivative 1−sqrt((η0−c)/(ηE−e))≤0. Thus single-space exact maximum in this scalar relaxation is
```math
 w\le(\sqrt c+\sqrt{\eta_E(1-c/\eta_0)})^2. \tag{2}
```
If c above threshold, trivial w≤η0+ηE suffices (and that is the scalar maximum). This is only an upper on actual operator realizations; no equality of matrix realizations claimed. Joint objective (1) may strictly improve the sum of the independent scalar maxima: their maximizing e,ρ splits must coexist in the same three orthogonal groups, and generally do not.

Synthetic resource diagnostic (not a q34 matrix or coherent full relaxation witness): η0=.050288,ηE=.000819,c1=.023793114,c2=.015, a=b=1. Both c_i below threshold. Independent cap sum ≈.052079849. Choose rational κ=8.1,γ=.883 in (1), obtain ≈.051062394, strict gain ≈.001017455. This illustrates strictness at comparable cross energies. Exact arithmetic certificate appended separately.

## 3. Shared skew-log weighted tangent across both leverage caps

Let positive squared singular values of U0 be x_k with count p0R, orthonormal positive eigenbasis q_k in Z1. For W2⊂W1, actual weights w_{i,k}=<q_k,P_{W_i}q_k> satisfy 0≤w2k≤w1k≤1. Define m_i=Σ_k w_{i,k}/R, c_i=Σ_k x_k w_{i,k}/R. Same total η0=Σ x/R. The audited skew lower Σ ln x_k/R≥−2L1 holds. For any fixed positive λ_2≤λ_1≤λ_0 use tangents ln x≤λ_l x−1−lnλ_l, weighted at each k by w2k, w1k−w2k, and 1−w1k. Summing once gives
```math
 \boxed{(\lambda_0-\lambda_1)c_1+(\lambda_1-\lambda_2)c_2
 \le 2L_1+\lambda_0\eta_0-p_0(1+\ln\lambda_0)
 +m_1\ln(\lambda_0/\lambda_1)+m_2\ln(\lambda_1/\lambda_2).} \tag{3}
```
By projection-angle leverage m_i≤ell_{i+1}+2 a_i (and m_i≤p0, m2≤m1). Substitute angle upper caps only with correct positive signs. This is exact affine shared entropy; choosing λ1=λ2 or λ0=λ1 recovers the prior single-space tangent at W1 or W2. It generalizes to any nested chain. If an a2/r3 resource is absent, can still retain m2≤m1 but the resulting joint bound need not improve over individual W1; no claim otherwise.

Important scope: the two-power model without b3 outer coordinates may have no independent bound on ell3 or a2. We have not proved a general strict c2<c1: U0 support can be inside long nil chains' terminal directions contained in both W1 and W2. Thus the joint bounds are valid new constraints, but strict gain at synthetic resources does not imply all remaining actual relaxation points are pruned. No global q34 claim.


Exact hosted outward BigInt diagnostic [exact source](evidence/q34-joint-cross-cancel-diagnostic.js) PASS at scale 10^9: threshold eta0²/(eta0+etaE)∈[.049482106,.049482126] > both c values; joint (1)∈[.051062396,.051062399], sum independent cap (2)∈[.052079840,.052079858], strict improvement≥.001017441. This is an algebraic resource example only, not a full relaxation witness. The code uses exact rational and integer-square-root enclosures without floating log computation.
