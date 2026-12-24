# Exceptional-orbit tradeoff: stronger effective trace resource r=.665

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This result improves the q35 LP trace resource without asserting a false universal trace bound. It uses a new exact scalar certificate and an exact elimination of the one exceptional even orbit. Independent mathematical and arithmetic audit passed; no q35 threshold claim.

The [previous universal trace](Composed-Resultant-Trace.md) r=.6525 is nearly optimal: even factor g0(z)=z²−2z+2 has roots 1±i, spectral energy X_g=4, trace T_g=2, degree2, ν₂g0(0)=1. Therefore an inequality T_e≤X_e−r m_e−α₂ ln2 can never have r>1−ln2/2≈.6534. But this orbit contributes very low characteristic 2-adic charge ν₂g0(−4)=ν₂26=1, so is inexpensive to treat separately.

## Scalar proof away from exceptional orbit

Use same x=|λ|²,B=|λ−1|²,S0=x+B,P=xB,K=S0²−S0+1,w=Φ6(λ),D=|w|²=K−3P,D2=|Φ6(w)|²=(D−1)²+(P−1)²−(D−1)(P−1). Also D4=|w²+1|²=(D−1)²+(D−P+1)², using 2 Re w=D−P+1. The polynomial Φ4(Φ6(λ))=(λ²+1)(λ²−2λ+2), the only even irreducible factor g0. For λ where all quantities positive, exact checker proves
S0−2−ln P−(1/5)ln D−(1/20)ln D2−(1/40)ln D4 ≥ .33.
Tails: S0≤1 implies P≤S0²/4, D≤K≤1, D2≤1 because D−1,P−1∈[−1,0] and a²+b²−ab≤max(a²,b²) for same-sign a,b. Also D4≤5 because |D−1|≤1, |D−P+1|≤2. Thus lhs≥S0−2−2ln S0+ln4−ln5/40, minimized on S0≤1 at1, strictly >.33. For S0≥6, P≤S0²/4,D≤S0²,D2≤3S0⁴,D4≤5S0⁴ (|D−P+1|≤max(D+1,P−1)≤2S0²). Thus lhs≥S0−2+ln4−ln3/20−ln5/40−2.7ln S0, increasing S0≥6 and endpoint >.33. Exact prechecks verify. On S0∈[1,6], y=3P/K∈[0,1], outward scalar checker completed 112,569 nodes, 56,285 terminal, zero unresolved. See [standalone exact checker](evidence/exceptional-trace-certificate.js) and [native replay log](evidence/exceptional-trace-certificate.log).
For retained even irreducible factors except g0, all resultants nonzero: Φ6,Φ6∘Φ6,λ²+1 monic odd constant, g0 explicitly excluded. Summation yields T_rest≤X_rest−r m_rest−α_rest ln2, r=(1+.33)/2=.665=133/200.

## Eliminate exceptional contribution with characteristic slack

Let z0 be exceptional degree divided by R, x=X_even/R total, α2 total norm valuation, and other variables from q35 joint entropy proof. The exceptional contribution satisfies X_g/R=2z0,T_g/R=z0, α_g/R=z0/2. Thus whole even trace bound
T_e/R≤x−r m_e/R−(α2/R)ln2+p z0,
where p≥r−1+ln2/2; choose p=3/250=.012 since ln2<.694. Old trace/energy/norm derivation unchanged except fourth row now has +p z0 on RHS:
(20+15r−2ln2)g+r x+(1+r)v≤(1+r)A−r b1−ln2/8−τ+(r+4ln2/q)j0+p z0.
Use audited [improved normalized spectral auxiliary](Q35-Normalized-Spectral.md) α=69/50, β=1.439, q35 Γ=2+8α/q, normalized C=.897≥(β/ln2)/Γ. For norm-aware characteristic, use actual exceptional combined valuation ν₂g0(−4)+2α ν₂g0(0)=1+2α per degree2 factor, rather than spectral upper bound. All other factors retain bound C times energy after dividing Γ. Therefore
16Tg+C x+j0≥T+Δ z0,
Δ=2C−(1+2α)/(2Γ)>.9, checked rationally (Γ=4052/1750). Indeed 2*.897−3.76/(2*4052/1750)>.9. Because x≥2z0 and p/r<2, define adjusted variable x'=x−(p/r)z0≥0. This weakens old energy and trace rows (x'≤x), leaves third rank-norm row unchanged (no x). Fourth strengthened trace row becomes same as above with x' instead of x and no z0 term. Characteristic necessity:
16Tg+C x'+j0 ≥T+(Δ−Cp/r)z0≥T,
since .9>Cp/r=.897*.012/.665. Thus any actual feasible case maps to feasible same four-resource LP with strengthened r=.665, no new variable. Caution: this is an effective LP resource after variable adjustment, NOT a universal trace inequality r=.665 for x true spectral energy. No exact q35 checker using strengthened coefficient yet.

The finite comparison proof is a reproducible computer-assisted scalar certificate. The LP effective-variable argument is written and independently audited; it is not end-to-end Lean verified.
