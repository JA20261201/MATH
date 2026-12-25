# Lower-trace spectral resources at negative trace

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary exact affine constraints for the all-rank-drop problem, complementary to existing **upper** trace spectral auxiliaries. They are valid whenever the established norm-aware group inequalities apply; no q33 full threshold is asserted.

Let d=2^b≥2 (here b=log₂ d, not a normalized rank), C=dI+A, integral A. Let s=dim ker C, a algebraic multiplicity of −d, R=E−d²s>0, g=(a−s)/R, X quotient by ker C in orthogonal splitting, A0=||X||²/R, τ=tr X/R. In the unresolved branch suppose E≤d²h, h>a, where h is the high Smith count. Then H'=h−a≥R(1/d²−g). Split generalized zero-primary of X with rank J_j of N^j, normalized z_j=J_j/R=j0−ell_j, energy v=||N||²/R. Let x,y be sums of squared moduli of even-constant and odd-constant irreducible factors, respectively, of the remaining nonzero spectrum after removing all −d and zero primary, divided by R (with multiplicities). Degrees m_e,m_o obey m_e/R+m_o/R=b_j−z_j−g, where b_j=rank X^j/R. Their traces T_e,T_o satisfy τ=−dg+(T_e+T_o)/R. Schur gives d²g+x+y+v≤A0. All are the variables already used in the norm-aware theorem.

## 1. Resultant at −1 gives a missing lower-trace rank inequality

For any monic integer polynomial without root −1, its product of |1+λ|² over roots is a nonzero integer square, hence log sum≥0. Since ln |1+λ|²≤ |λ|²+2 Re λ (ln u≤u−1), total trace≥−half total squared root energy. Even-constant irreducible factors cannot be t+1 because its constant is odd. In the odd product strip every exact root −1 (say m_- copies), whose trace and energy are −m_- and m_- respectively. Applying the bound to remaining roots yields
T_e/R ≥−x/2,
T_o/R ≥−y/2−m_-/(2R) ≥−y/2−m_o/(2R).
Therefore
−2τ≤2dg+x+y+m_o/R
≤A0+b_j−v−z_j+(2d−d²−1)g−m_e/R.
Equivalently
z_j+v+m_e/R+(d−1)^2 g≤A0+b_j+2τ.                  (LT1)
In particular dropping nonnegative m_e/R and using b_j−z_j=b1−j0 gives
j0+v+(d−1)^2g≤A0+b1+2τ.
This is independent of j. At d4 the g coefficient is9; the row becomes stringent for negative τ. No analogous restriction is obtained by treating roots as nonnegative; this is specifically a lower trace using the −1 resultant.

One may retain a weak explicit degree lower from the same primary groups. After quotient by generalized −d and zero primaries, the residual nonsingular D has coker(dI+D) 2-primary group G''. Its minimal generator count is dim_F2 ker D mod2, since d even. This is at most algebraic multiplicity of zero in the reduced characteristic polynomial, itself ≤m_e because every odd-constant factor remains nonzero at0 mod2. Finite 2-primary subgroup/quotient generator counts are monotone. In the higher-power group proof the residual quotient D_j has exponent ≤2^{q_j} and generator count≤m_e, so
q_j H'−bJ_j ≤ log₂ |D_j| ≤q_j m_e.
Thus m_e/R≥1/d²−g−(b/q_j)z_j (a weak inequality suffices).
Substitute in LT1:
(1−b/q_j) z_j+v+[(d−1)^2−1]g ≤A0+b_j+2τ−1/d².    (LT2)
At d4 q_j=33 or31, coefficients are (1−2/q_j),8,−1/16. Intersect with LT1 and m_e≥0. This is an arithmetic rank/trace resource independent of any scalar coefficient optimization.

## 2. Trace-aware determinant tangent for the even factor

For any fixed L>0, tangent ln u≤ln L²+(u−L²)/L² at u=L² applied to |d+λ|² gives
ν₂ f(−d) ln2 ≤ln |f(−d)|
≤A_L m_e + R x/(2L²)+(d/L²)T_e,
A_L=ln L+(d²−L²)/(2L²).
Every retained even irreducible factor has no root −d by removal of that primary; products nonzero. From the odd lower trace above,
T_e/R≤τ+d g+y/2+m_o/(2R)
=τ+(d−1/2)g+y/2+(b_j−z_j−m_e/R)/2.
Set A'_L=A_L−d/(2L²)>0; choose L=d for example at d4, A'_L=ln4−1/8>0. Then use integer norm inequality m_e≤Rx−2α₂ ln2 (α₂=ν₂f(0), since ln |f(0)|²≥2α₂ ln2 and ln u≤u−1), and y≤A0−d²g−x−v. This yields
ν₂ f(−d) ≤ ((A'_L+(1−d)/(2L²))/ln2) R x
 + (d/(L² ln2)) R[τ+(d−1/2−d²/2)g+(A0−v+b_j−z_j)/2]
 −2 A'_L α₂.
Combine exact higher-power group inequalities L_j=q_j H'≤bJ_j+ν₂ f(−d), α₂≥(b/q_j)(L_j−bJ_j), with q_j≥b and A'_L>0. Here L_j denotes group length only, not lattice log covolume. Put
Γ=b(1+2b A'_L/q_j),
K=d/(L² ln2 Γ),
Cx=(A'_L+(1−d)/(2L²))/(ln2 Γ),
T=q_j/(b d²).
After dividing by Γ R and using H'/R≥1/d²−g, the exact necessary affine row is
T ≤ [d²T+K(d−1/2−d²/2)] g +(1−K/2) z_j + Cx x
    −K v/2 +K(τ+A0/2+b_j/2).                        (LT3)
This can be integrated alongside current characteristic/upper-trace rows, with z_j=j0−ell_j and actual nonnegative variables. For fixed rational L (e.g. 4,3.5), use exact outward logs, round coefficients downward or upward according to the chosen inequality direction, and retain only required sign in elimination. No need to assume Cx positive for validity of row, though these sample anchors yield positive coefficients.

A simpler variant uses T_o/R≥−y instead of the −1 resultant and m_o. Then T_e/R≤τ+dg+y; A_L>0 permits the same integer norm substitution. Define Γ=b(1+2b A_L/q_j), K=d/(L² ln2 Γ), C=(A_L+(1−2d)/(2L²))/(ln2 Γ). This gives
T≤[d²T−K(d²−d)]g+z_j+C x−K v+K(τ+A0).             (LT4)
Use LT3 and LT4 as separate alternatives. Both directly penalize negative τ, unlike upper-trace estimates with −τ on RHS. No new degree assumptions.

These rows were derived analytically, not from fitting a sampled feasible point. At d4 q33 with anchor L=4, LT3 coefficients approximately K=.1564,Cx=.7306, lower x coefficient than existing norm-only .8894; τ positive may make LT3 weaker, while τ negative can tighten it. No exact central box closure or priority claim is made. Use with all previously valid resources, not as a replacement outside proven comparisons.

## 3. Additional upper lattice-log bound

For the active Gram resources in [All-Power-Active-Gram-Nil-Cancellation.md](All-Power-Active-Gram-Nil-Cancellation.md), retain the actual unfiltered transfer inequality and the exterior-power upper on the numerator: lambda_j ≥ j Huni_j − delta_j + L_j and lambda_j ≤ j Htop_j. Consequently

```math
 L_j\le\delta_j+j(H_j^{\rm top}-H_j^{\rm uni})
 \le\delta_j+\frac{jb_j}{2}\log u_{\max}.
```

The second inequality uses any established top-rank energy fraction upper u_max>0. It is valid even when this new upper is negative (in which case L_j≥0 is impossible). Substitution in (H1), with its same valid top-energy cap A_j, gives another independent upper on c Delta_N+(1+c) eta0. Intersect with (H3) rather than counting the lattice determinant twice. For j=2 the cap from the first-power transfer yields

```math
 c\Delta_N+(1+c)\eta_0\le
 B_2+3.67(\delta_2+b_2\log u_{\max}).
```

The proof and weak-inequality case have independent mathematical audits. This is a necessary constraint; no new global exclusion or Lean count is claimed. The optional [fixed-point code fragment](evidence/q33-lowertrace-allpower-cancel-patch.js) implements LT1/LT2 and H1/H3 at j=2, not the entire threshold proof.
