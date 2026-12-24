# Unfiltered nil-column determinant factorization (scale d rather than +1)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Standalone necessary volume refinements for future joint entropy work; independently reviewed ordinary-mathematics proof, no q34 theorem. This avoids the +1 angle obstruction on a different factor by working with the actual invariant nil image subspace, whose dI+N determinant is exactly d^rank.

Use earlier block A=[−dI,U;0,X], C=[0,Y], Y=[U;dI+X], normalized R, A0=||X||²/R, eta=||U||²/R, trace tau=tr X/R. Let N=X restricted to generalized zero-primary L0, v=||N||²/R, v_j=||N|im N^j||²/R, W_j=im X^j, r_j=dim W_j, rho=r_j/R. Split W_j orthogonally into W_N=im N^j and its orthogonal complement in W_j, dimension zR=J_j and mR=r_j−J_j. Here W_N invariant; W_D need not invariant. Orthogonal primary flag in X gives cross-block squared energy ≤xi R=A0R−vR−d²gR−xR−yR, where x,y true residual spectral energies.

## 1. Exact nil block factor and graph bound

Let N_W=N|W_N, U_W=U|W_N. Since N_W nilpotent, dI+N_W invertible with det d^{J_j}. Set T=U_W(dI+N_W)^−1. Then
Y|W_N=[T;I] · (dI+N_W),
A^T Y|W_N=[−dT; X^T|W_N+U^T T] · (dI+N_W).
These are exact factorizations using standard orthonormal W_N metrics; there is no quotient by +1 eigenspace here. Consequently log vol(Y|W_N)/R=z ln d+Gamma_1 where Gamma_c=(1/(2R)) ln det(I+c T^*T).

For any c>0, Gamma_c is graph log for nil −N_W^*/d and cross block sqrt(c) U_W^*/d (transpose doesn't change graph singular product). Apply the audited [Riccati actual-tail estimate](Robust-Nil-Angle-Riccati.md), using σ_i(N_W)≤σ_i(N) by restriction singular minmax, ||U_W||²≤eta R and ranks both≤J_j:
Gamma_c ≤ ((r+1)/(r−1)) [ (1/R) Σ_i ln^+(r σ_i(N)/d) + sqrt(2 c eta z)/d ]
for any r>1. If a=v/(J1/R)<1 and a r²/d²<1, tail ≤Delta_N/[2 ln(d²/(a r²))] via earlier scalar entropy inequality. This scale d suppresses high singular tail more than previous (I−N)^−1 angle bound.

## 2. Bound A^T Y nil columns without unnormalized inverse cost

Let M=[−dT; X^T|W_N+U^T T] and W=(I+c T^*T)^−1/2. Then vol(M)=vol(MW) exp(Gamma_c R), exact right multiplication determinant. Since positive target rank, full column volume applies. Singular formula gives
||T W||² =Σ t_i²/(1+c t_i²)≤(1/c)Σ ln(1+c t_i²)=2 Gamma_c R/c,
||T W||_op≤1/sqrt c.
Thus ||U^T T W||_F≤sqrt(eta R/c). Orthogonal L0 flag X=[N,B;0,D] gives ||X^T|W_N||²≤(v+xi)R. W contraction. Therefore
||MW||²/R≤2d² Gamma_c/c + (sqrt(v+xi)+sqrt(eta/c))².
AMGM on J_j columns and determinant d^{J_j} yield
log vol(A^T Y|W_N)/R ≤ z ln d + Gamma_c + (z/2)ln[(2d² Gamma_c/c+(sqrt(v+xi)+sqrt(eta/c))²)/z].
When z=0 omit group. This may be combined with independent other-column volume upper by Hadamard/Fischer (Gram determinant upper by product diagonal blocks), and rank-j quotient determinant entropy for X^j. It preserves correlation with graph charge; choose c to trade angle scale and Frobenius contribution.

## 3. Simpler transfer without left transpose

Left multiplier A^j instead of A^T A^j also maps torsion coker C to coker A^j C with kernel killed d^j (mod C polynomial acts (−d)^j); rank A^j C=r_j because Y injective. Same positive torsion lower q'=(q−(j−1)b) on h−s high finite factors. Its nonzero column block is Y X^j.

Split Y|W_j columns into W_N, W_D and apply volume Hadamard. Nil group exact log z ln d+Gamma_1. Other group squared Frobenius:
||Y|W_D||²=||U|W_D||²+||X|W_D||²+d² dim W_D+2d tr(P_WD X|W_D)
≤R[1−v_j+d²m+2d tau].
Here W_j invariant, nil restriction trace0, so complement diagonal trace is trX (quotient off im X^j nilpotent), and X restriction to W_N energy v_j R. Hence
log vol(Y|W_j)/R ≤ z ln d+Gamma_1+(m/2)ln[d²+(1−v_j+2d tau)/m].
For m=0 omit second term. Combine with previously proved exact quotient-chain binary/mixed nil entropy upper for vol X^j. This is a genuinely different transfer testing precise nil and nonnil allocations, though its scalar baseline alone is not stronger.

## Diagnostic and limits

At rational q34 witness rho=(1.158,1.112,1.092), z=(.737,.691,.671), v=.5,v1=.4883,v2=.4667, eta=.0004,tau=.25, even/odd counts etc, the simpler transfer upper with Gamma optimistically zero and separate binary factor allocations still has positive margins approximately +.092,+.068,+.091 for j1,2,3. Additional within-nil dispersion may tighten, but no direct exclusion. The A^T Y nil-column weighted bound likewise has nonnegligible robust Gamma correction from actual high singular tail and eta, so no proven q34 closure. These resources are analytically valid possibilities for later coupled bounds, not justification for a huge interval run.
