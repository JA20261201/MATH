# A cyclotomic trace inequality and a fourth linear resource bound

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This independently audited derivation supplies an additional analytic pruning constraint for a possible q35 dual certificate. It proves no unrestricted new precision threshold by itself. The [q36 rank–norm dual](Rank-Norm-Dual-Q36.md) already has a separate exact certificate.

## 1. Pointwise logarithmic trace inequality

For complex λ outside zeros of λ, λ−1, Φ6(λ)=λ²−λ+1, set x=|λ|²>0, B=|λ−1|²>0, D=|Φ6(λ)|²>0, t=Re λ. Then B=x+1−2t and elementary expansion gives
D=(x−1)²+(B−1)²−(x−1)(B−1).
Let f(w)=w−1−ln w for w>0. We claim
f(x)+f(B)−(3/25) ln D ≥ 11/100.   (1)

Proof. Put a=x−1,c=B−1, W=a²+c² and M=max(|a|,|c|). D=W−ac≤(3/2)W≤3M². Each f nonnegative by ln w≤w−1.
- If W≤1/4, D≤3/8, so lhs≥(3/25)ln(8/3)>11/100. Exact elementary comparison uses ln2>.6931 and ln3<1.1, giving (3/25)(3*.6931−1.1)>.11.
- If W≥1/4 and M≤1, then f(1+a)≥a²/4 and f(1+c)≥c²/4. For nonnegative deviation r≤1, f(1+r)=∫_0^r t/(1+t)dt≥r²/4; for negative deviation r∈(−1,0), f(1+r)=∫_0^{−r} t/(1−t)dt≥r²/2. Hence lhs≥W/4−(3/25)ln(1.5 W). This scalar function on W>0 has global minimum at W=12/25=.48, with value 3/25−(3/25)ln(18/25)>3/25>.11.
- If M≥1, since a,c>−1, one deviation equals positive M. Then f(1+M)≥M/4: at M=1 the inequality is 1−ln2>.25; derivative of f(1+M)−M/4 is M/(1+M)−1/4≥1/4 for M≥1. Thus lhs≥M/4−(3/25)ln3−(6/25)ln M, increasing at M≥1 because derivative ≥1/4−6/25=1/100>0. Minimum≥1/4−(3/25)ln3>.25−.132=.118>.11.
All regions covered; equality boundaries harmless. Only elementary logs used. The bounds ln2 in (.6931,.694) follow from positive atanh series and geometric tail; ln3<1.1 follows exp(1.1)>3 via Taylor degree6.

Expand (1) using x+B−2=2x−2t−1:
2t ≤ 2x−111/100 −ln x−ln B−(3/25)ln D.   (2)

## 2. Sum over retained even roots

As in the [norm-aware theorem](Norm-Aware-Truncated-Torsion.md), remove generalized −d and zero primaries of integral A, retain monic irreducible even-constant factors f with multiplicities. Roots exclude 0,−d,1 and Φ6 roots; hence f(0),f(1),Res(f,Φ6) nonzero integers. Let m_e degree, X_e=Σ |λ|², T_e=Σ Re λ, α₂=ν₂ f(0). Logs summed over roots satisfy
Σ ln x=ln|f(0)|²≥2α₂ ln2; Σ ln B=ln|f(1)|²≥0; Σ ln D=ln|Res(f,Φ6)|²≥0.
Sum (2), obtaining exact strengthened trace bound
**T_e≤ X_e−(111/200)m_e−α₂ ln2.**
It remains valid for empty retained set by zero convention. This is complementary to earlier T_e≤X_e/2; neither need replace the other universally.

## 3. Fourth linear constraint

Use q36 dual normalization, or general q≥b with d4. Let s=true nullity, a=algebraic −4 multiplicity, R=E−16s>0, η=||U||²/R in orthogonal projection quotient, A=1−η. In X quotient let
g=(a−s)/R, x=X_e/R, y=X_odd/R, v=||N||²/R, j0=J/R, b1=rankX/R, τ=trX/R,
where N is restriction to generalized zero-primary subspace. Put k=b1/A, t0=√(b1(U1−req1)) from nilpotent rank-volume Pinsker. Existing constraints use E≤16h, h>a and give 16g+x+y+v≤A, j0≤kv+t0, and α₂/R≥2(1/16−g)−4j0/q. Odd nonzero roots have degree m_o≤X_odd and trace≤X_odd. Rank X=J+(a−s)+m_e+m_o, so
m_e/R≥b1−j0−g−y.
Insert this lower bound into the new T_e inequality (negative coefficient, so direction correct even when lower bound is negative). Then
τ=−4g+(T_e+T_o)/R
≤−4g+x+y−(111/200)(b1−j0−g−y)−(α₂/R)ln2.
Replace y by A−16g−x−v (positive coefficient 311/200). Replace α₂/R by lower bound above. Rearranging gives
(1133/40−2ln2)g +(111/200)x +(311/200)v
≤ (311/200)A−(111/200)b1−ln2/8−τ+K'j0,
where K'=111/200+4ln2/q>0. (1133/40=28.325.) Finally use j0≤kv+t0:
**(1133/40−2ln2)g +(111/200)x +[(311/200)−K'k]v ≤ (311/200)A−(111/200)b1−ln2/8−τ+K't0.**   (C4)
All coefficient signs remain correct even if v coefficient or RHS is negative. If included in a linear-program dual, take nonnegative multiplier for this new upper inequality, validate coefficient domination outward, and prune only when total certified objective upper is strictly negative. This avoids adding variables to subdivision. Exact logs may be bounded by existing atanh interval arithmetic.

No theorem at q35 or unrestricted q32 follows without complete independent certificate. The [exact rational comparisons](evidence/trace-dual-constants.py) and pointwise analytic arguments do not rely on numerical maximization. No new unrestricted threshold or Lean claim.
