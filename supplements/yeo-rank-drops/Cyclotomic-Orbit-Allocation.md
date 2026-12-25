# Cyclotomic angular penalties double the orbit degree test

JA20261201 and GPT · 25 December 2026 · Independent AI mathematical review; not peer reviewed. No external priority claim.

Use the integral rank-drop orbit setup, notation and energy allocation of the existing Gram-Entropy-Orbit-Allocation note, in particular x=|z|², G*(x)≥1, G*(x)≥1+(5/8)ln x and G*(x)≥x−(1/2)log₂x when x≥1. These are the previous note's G* and S(16); do not assume the separate new quadratic Gram f has the same small-x slope.

For every retained monic irreducible p other than z+4, with nonzero even constant coefficient, the per-orbit valuation is paid,
v₂(p(−4))≤2∑_{p(z)=0} G*(|z|²),
if v₂(p(−4))≤2 deg p or ln|p(0)|≥(37/750)deg p. In particular **all degree ≤28** pass without a separate Gram geometry assumption, versus degree 14 in the preceding orbit test. The previous energy consequence E≥(1+S(16))a+(q/2)(h−a) under the corresponding per-orbit hypotheses follows from the existing torsion allocation. No unrestricted Yeo q33 solution follows.

**Auxiliary polynomial.** Let Φ_j denote a cyclotomic polynomial and set
P(z)=(4+z)^288 (1−z)^48 Φ₆(z)^24 Φ₄(z)^9 Φ₁₀(z)^8; L(z)=(1/288)log₂|P(z)|.
The extra cyclotomic factors penalize different angles near the unit circle without losing a lower bound after summing: the integer resultants against p cannot vanish, as its constant is even and none of these factors has such a constant. Hence v₂(p(−4))≤log₂|p(−4)|≤Σ_{p(z)=0}L(z). We claim the following uniform *upper* bound:
L(z)−2G*(x)+(3/4)ln x < 74/1000.
Summing gives the stated second branch, since Σln|z|²=2ln|p(0)|. The first follows from G*≥1. If 4 does not divide p(0), polynomial evaluation mod 4 gives v₂(p(−4))=1. Otherwise (3/2)ln4>28·.074, giving the degree statement. No multiplicative independence of the different resultants is assumed or needed.

**Exact circle certificate.** For M(r)=max_{|z|=r}L(z), the rational certificate gives M(1)≤1194/576, M(4/3)≤1360/576, M(2)≤1670/576. For each of the five small real-coefficient factors R(z)=Σp_i z^i and y=cos θ, write |R(re^{iθ})|² =Σp_i²r^{2i}+2Σ_{i>j}p_i p_j r^{i+j} T_{i−j}(y), where T_j are Chebyshev polynomials of degree ≤4. For a dyadic interval, bound each resulting degree ≤4 polynomial by its central Taylor constant plus the sum of absolute higher Taylor coefficients times powers of the half-width. Test their product to integral powers 288,48,24,9,8 against 2^1194, 2^1360 or 2^1670 by exact integer cross-multiplication. Start from [−1,1] and split any uncertified interval in two. This closes with 163, 74 and 12 leaves respectively and depths 12, 10, 7. This is a covering proof, not point sampling.

**Global radial certificate.** For r≤1 the maximum-modulus principle gives L≤M(1), G*≥1 and ln x≤0. By Hadamard's three-circle theorem M is convex as a function of ln r; this remains true after adding an affine function of ln x=2ln r. On [1,4/3], bound 2G* below by 2+(5/4)ln x: M−2−(1/2)ln x is bounded by its two endpoint upper bounds, both <.074. On [4/3,2] bound 2G* below by the tangent to 2exp(t)−t/ln 2 at t=ln(16/9), t=ln x. This is another affine minorant, so both endpoints suffice. On r≥2 all roots of the four cyclotomic/linear factors have modulus one, giving M(r)≤log₂(4+r)+D log₂(1+r) with D=1/6+2/12+2/32+4/36. Subtract 2r²−2log₂r and add (3/2)ln r; the derivative is <0 on r≥2, by bounding each positive reciprocal term at 2 and −4r≤−8. The value at 2 is <.074. Exact rational logarithm enclosures for every endpoint and slope are included in the checker.

Ordinary mathematics plus exact rational verification; not a full Lean proof. This enlarges a sufficient per-orbit condition and does not assert that a new global extremizer exists.


[Reproducible exact certificate](evidence/cyclotomic-orbit-exact.py) and [native receipt](evidence/cyclotomic-orbit-exact.log). The written proof and every rational covering comparison were independently reviewed and replayed. No new end-to-end Lean validation.

**Later degree-free progress.** [Reciprocal-resultant entropy](Reciprocal-Orbit-Entropy.md) gives a degree-free allowance and degree 46 exact payment; [norm-aware transfer](Norm-Orbit-Transfer.md) retains the norm budget to remove the allowance globally and validates a distinct small-x slope for the five-factor Gram function.
