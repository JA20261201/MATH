# Composed-resultant trace auxiliary δ=61/200

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This improves the previous independently audited [δ=.27 trace bound](Cyclotomic-Trace-Strong.md). For complex λ with no zeros of λ, λ−1, Φ6(λ), or Ψ(λ)=Φ6(Φ6(λ)), write x=|λ|², B=|λ−1|², S0=x+B>0, P=xB>0, K=S0²−S0+1, w=Φ6(λ), D=|w|²=K−3P>0. The second resultant is monic Ψ(λ)=λ⁴−2λ³+2λ²−λ+1, constant odd. With t=Re λ, B=x+1−2t and Re w=2t²−x−t+1=(S0²−4P−S0)/2+1. Thus D−2 Re w=P−1. Using the earlier identity on w,
D2=|Φ6(w)|²=(D−1)²+(P−1)²−(D−1)(P−1)>0.
We prove
f(x)+f(B)−(1/4) ln D−(1/20) ln D2 ≥61/200=.305,
where f(z)=z−1−ln z. Left equals S0−2−ln P−.25ln D−.05ln D2.

If S0≤1 then P≤S0²/4, D≤K≤1, D2≤3 because |D−1|,|P−1|≤1, and lhs≥S0−2−2ln S0+ln4−.05ln3. Derivative 1−2/S0<0, so ≥ln4−1−.05ln3>.305 (exact log check). If S0≥6, P≤S0²/4, D≤K≤S0², D2≤3 S0⁴ because deviations bounded by S0², and lhs≥S0−2+ln4−.05ln3−2.7ln S0, increasing S0≥6; endpoint strictly >.305. Exact interval prechecks verify both.

Otherwise 1≤S0≤6. Relax P=y K/3 for any y∈[0,1], so D=K(1−y), dropping further x,B real admissibility. Exact outward interval checker below on S0,y bounds P,D,D2 above, and verifies lower S0−2 minus log upper terms >.305. Nonpositive entire intervals can be excluded because actual P,D,D2>0. Midpoint splitting covers whole rectangle and no unresolved tiny boxes permitted. All interval logs via existing atanh rational series with proven tail, no floating values. Exact V8 replay:
{"count":70797,"h":[0,35399],"steps":35398,"left":0}
All 35,399 terminal boxes strict. Independent analytic audit and exact V8 replay pass.

For product of even-constant irreducible factors f after removing zero and −4, roots exclude λ,λ−1,Φ6,Ψ zeros: each of Φ6,Ψ monic integer constant odd, hence any monic irreducible integer factor has odd constant (product constant1). Resultants are nonzero integers. Sum the scalar inequality and use Σ ln x≥2α₂ ln2, Σ ln B,ln D,ln D2 ≥0. Then
**T_e≤ X_e−(261/400)m_e−α₂ ln2**.
This replaces r=.635 by .6525 in fourth trace resource; coefficient g=20+15r−2ln2 etc. This standalone scalar theorem does not prove q35 unrestricted by itself.

[Standalone exact checker](evidence/composed-trace-certificate.js) and [native replay](evidence/composed-trace-certificate.log). No q35 or unrestricted lower precision proof or additional Lean claim.

## A limit of aggregate trace-only tuning

The even irreducible orbit g(t)=t²−2t+2 has roots 1±i, X=4, T=2, m=2, and ν₂g(0)=1. Any uniform inequality T≤X−r m−ν₂g(0)ln2 must therefore have r≤1−(ln2)/2, approximately .65343. The present r=261/400=.6525 is close to that upper bound. Yet this orbit has g(−4)=26, with valuation 1. This suggests splitting it away and exploiting its low valuation rather than indefinitely adjusting a universal trace constant. This is a limitation of the specified trace bound, not a counterexample to the general rank-drop conjecture.
