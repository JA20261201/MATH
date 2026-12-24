# Joint spectral, trace and degree resource for the quarter grid

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

A new exact necessary inequality, **not a q34 saturation theorem**. Let z ∈ C avoid the roots of the displayed logarithmic factors. The following scalar inequality holds:
ln|4+z| + (4909/1000) ln|z|² + 5 Re z + 5
+ 2 ln|Φ1(z)|² + (3483/100000) ln|Φ4(z)|²
+ (74208/100000) ln|Φ6(z)|² + (3281/100000) ln|Φ10(z)|²
+ (27821/100000) ln|Φ6(Φ6(z))|² ≤ (775/100)|z|².
All displayed coefficients are exact rationals, and Φ6(Φ6(z))=z^4−2z³+2z²−z+1. This polynomial and all listed Φ have odd constant terms.

Candidate selection used a finite numerical optimization; proof is exact outward BigInt arithmetic. A native Node replay exhausted 7,239 nodes, 3,620 certified leaves, 3,619 bisections, zero unresolved. [Standalone exact source](evidence/q34-joint-spectral-trace-certificate.js) and [native replay](evidence/q34-joint-spectral-trace-certificate.log). An independent V8 replay matched all counts; mathematical reduction and code/analytic tails independently audited.

Tails: write r=|z| and K=1+2α+2Σ c_i deg P_i where coefficients c_i on ln|P_i|². For r≤r0=1/4, bound all logs from above by absolute-coefficient polynomial evaluations at r0, ln(4+r0), αln r0², λr0+ν; the exact checker proves the sum negative. For r≥rL=4, the same radial majorant is at most its rL value plus K ln(r/rL)+λ(r−rL), because each polynomial absolute sum grows by at most (r/rL)^deg. Using ln(r/rL)≤(r−rL)/rL and β(r²−rL²)≥2βrL(r−rL), the two exact tests at rL suffice. Compact domain X=|z|²∈[1/16,16], U=Re z∈[−4,4] with U²≤X. The previously audited [q35 polynomial magnitude](Q35-Normalized-Spectral.md) and interval gradient code is unchanged except new parameters, range, tail tests, and λU+ν included in interval total and center, λ in U gradient. All pruning strict and outward rounded, exact final zero pending.

Sum over roots (with multiplicity) of retained even-constant irreducible residual factors f. Each logarithmic integer resultant is nonzero because its auxiliary polynomial has odd constant term (even-constant monic irreducible factor cannot divide it). Drop nonnegative resultant log sums. Let Ex be squared spectral energy, Te real trace, me degree, a2=ν2 f(0). With α=4909/1000, β=775/100, λ=ν=5, valuation gives
ν2 f(−4)+2α a2+(λ/ln2)Te+(ν/ln2)me ≤ (β/ln2)Ex.
Use the [higher-power group bounds](Higher-Power-Norm-Entropy.md) in the [earlier q35 proof](Rank-Entropy-FM-Q35.md) at q_j=q−2(j−1)≥2: ν2 f(−4)≥q_j(h−a)−2J_j and a2≥2(h−a)−4J_j/q_j. Putting Γ=2+8α/q_j, T=q_j/32, C=β/(Γln2), L=λ/(Γln2), M=ν/(Γln2), z_j=J_j/R, x=Ex/R, y=Eodd/R, g=(a−s)/R, v=nilpotent energy/R, A0=1−η, τ=tr X/R, b_j=rank X^j/R, gives necessary
16Tg+Cx+z_j ≥ T+L Te/R+M me/R,
since (h−a)/R≥1/16−g and (q_j+4α)/Γ=q_j/2.
Odd residual trace ≤yR and odd degree ≤yR, so Te/R≥τ+4g−y, me/R ≥ b_j−z_j−g−y. Then substitute y≤A0−16g−x−v, valid in this direction because L,M>0. The exact correlated row is
(16T−20L−15M)g+(C−L−M)x+(1+M)z_j ≥ T+(L+M)v+Lτ+M b_j−(L+M)A0.
Because β−λ−ν=7.75−10<0, the coefficient of x is negative. Replacing x by the [established adjusted x′=x−(p0/r)z0≤x for the exceptional orbit](Exceptional-Orbit-Trace.md) weakens this necessary inequality; no incorrect claim that the original sharp trace inequality holds for that orbit. This is a new joint resource: it correlates bounds that separate trace and norm LP rows discard.

A bounded numerical q34 diagnostic still exhibits feasible relaxed parameters after adding this row and strengthened norm-rank tangents; this is not an actual matrix counterexample and no q34 closure is claimed. The scalar proof is computer-assisted, not Lean formalized.
