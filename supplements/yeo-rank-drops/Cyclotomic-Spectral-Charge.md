# Improved even-orbit spectral charge by cyclotomic resultant (d=4)

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Exact BigInt interval certificate: 23,417 nodes, 11,709 terminal prunes, 11,708 binary splits, zero unresolved, with independent analytic and arithmetic review. This is a stronger **subclass** theorem, not a proof of unrestricted q34, q35, or q36.

## 1. Pointwise auxiliary inequality

For any complex z such that z, z−1, z+4, and z²−z+1 are nonzero, write x=|z|²>0 and u=Re z, so u²≤x. Define
A=|z+4|²=16+x+8u,
B=|z−1|²=x+1−2u,
D=|z²−z+1|²=x²−x+1−2u(x+1)+4u².
The following pointwise estimate holds:
(1/2)ln A +(33/25)ln x +(33/500)ln B +(113/2000)ln D ≤ (184/125)x.
The constants are exact rationals. If A,B,D vanish at an excluded point, the logarithmic bound can be interpreted in the limiting −∞ sense; only nonzero values will be needed.

**Small tail x≤1/4.** Triangle inequalities give ||z+4||≤9/2, |z−1|≤3/2, |z²−z+1|≤7/4. With all auxiliary coefficients positive, the left side is bounded above by
ln(9/2)+(33/25)ln(1/4)+(33/250)ln(3/2)+(113/1000)ln(7/4)<0.
This strict scalar comparison is checked in the standalone code with outward log enclosures (not floating approximations).
**Large tail x≥4.** Upper bound left side by
ln(4+sqrt x)+(33/25)ln x+(33/250)ln(1+sqrt x)+(113/1000)ln(1+sqrt x+x).
Each positive log term divided by x decreases for x≥4. Indeed for f(x)=ln of the corresponding inner function, derivative of f(x)/x has sign xf'(x)−f(x). For ln(4+√x) and ln(1+√x), xf'<1/2 while f(x)>1. For ln x, xf'=1<ln4. For ln(1+√x+x), xf'=(x+sqrt x/2)/(1+sqrt x+x)<1<f(x). At x=4 the upper numerator ln6+(33/25)ln4+(33/250)ln3+(113/1000)ln7 <4(184/125), also certified exactly in code.
**Compact region.** x∈[1/4,4],u∈[−2,2],u²≤x. Apply exact outward interval operations to A,B,D on each subbox. Because all logarithm coefficients are positive, an upper enclosure is computed by evaluating each logarithm at the outward upper endpoint of its argument (and x at upper endpoint). If any argument upper≤0, box contains no admissible points. Compare summed upper to β x_lower. Prune if strict; otherwise split longest coordinate at exact integer midpoint. At each node clamp |u|≤upper sqrt(x_max) and x_min≥lower u²; these are necessary constraints and outward rounded, so no admissible point removed. The exact 10^9 fixed-point checker exhausts all boxes. Outward ln uses exact range reduction by powers2 and atanh series t=(y−1)/(y+1)∈[0,1/3], 12 terms, upper remainder one unit; 18 S_fixed <200·3^25 verifies tail bound. Square root via integer Newton iteration and upper ceil. Counts above, no unresolved. The bound is strict on actual admissible points of compact region; weak inequality suffices.

## 2. Spectral and valuation consequences

Keep prior characteristic quotient notation: a algebraic multiplicity of −4, J rank on generalized zero primary subspace, R'=E−16a. For a<h take saturated generalized−4 lattice quotient, preserving at least h−a high finite Smith factors in nonsingular C'; then saturated generalized-zero lattice N₀ of rank J yields exact finite cokernel sequence G₀→G'→G''. For d4 the order divisibility |4G'| divides |4G₀||G''| because G₀[4] injects into G'[4]. Nilpotent |G₀|=4^z and |G₀/4G₀|≥4^(z−J) via Smith ⇒|4G₀|≤4^J. Thus q(h−a)≤2J+v₂|det C''|. The full proof and semisimple case audited in [the preceding characteristic and nilpotent-block proof](Semisimple-Zero-and-Q36-Obstacle.md).

Let f be product with multiplicities of monic irreducible integral characteristic factors of final A quotient with even constant. Odd-constant factors give odd value at −4 so v₂|det C''|=v₂|f(−4)|. All roots λ avoid 0,−4 by quotient; avoid 1 by odd constant of x−1; avoid roots of Φ₆(x)=x²−x+1 because Φ₆ monic irreducible (discriminant −3) with constant+1. So f(0),f(1),Res(f,Φ₆) are nonzero integers. In particular
Π |λ|²=|f(0)|²≥1,
Π |λ−1|²=|f(1)|²≥1,
Π |λ²−λ+1|²=|Res(f,Φ₆)|²≥1.
If f=1, treat root sum as zero and determinant odd. If m>0, summing the pointwise inequality over its complex roots with multiplicity gives
ln |f(−4)| + (33/25)ln|f(0)|² + (33/500)ln|f(1)|² + (113/2000)ln|Res(f,Φ₆)|² ≤ β X,
where X=Σ|λ|²≤R' by original Schur bound. All additional terms nonnegative. Hence
v₂ f(−4) ≤ ln |f(−4)|/ln2 ≤ (184/(125 ln2)) X.
Checker exact comparison β < (34/16) ln2 (e.g. ln2>6931/10000) gives sharpened characteristic restriction
q(h−a) ≤ 2J+(184/(125 ln2)) X.

If zero semisimple, J=0. For d4, q≥34, R' ≥ (q ln2/β)(h−a)>16(h−a) whenever a<h. If a≥h, E≥16a trivial. Thus E≥16h and F_k=16k in every dimension for this subclass; equality characterized by A=−4P, rank-k orthogonal projection P with 4P integral. Non-normality, complex spectra, defective −4 allowed, provided zero semisimple. If q36 and J≤R'/16, inequality gives RHS < (36/16)R' (using X≤R'); similarly q35 and J≤R'/32. Thus any unrestricted d4 candidate at q36 with E≤16h and a<h must have J>R'/16, strengthening prior /40. No unrestricted plateau improvement below37 asserted.

[Standalone exact checker](evidence/q34-cyclotomic-certificate.js) and [native replay log](evidence/q34-cyclotomic-certificate.log). Run `node evidence/q34-cyclotomic-certificate.js`. All bounds use integer outward rounding. This is a computer-assisted written proof, not an end-to-end Lean theorem.
