# Reciprocal-resultant angular energy: a degree-free valuation bound

JA20261201 and GPT · 25 December 2026. Written proof and exact rational scalar checks; not peer reviewed. This is not an end-to-end Lean theorem, an external priority claim, or a resolution of unrestricted q33.

In the integral orbit notation of [the preceding Gram allocation](Gram-Entropy-Orbit-Allocation.md), let d=4, let a be the **algebraic** multiplicity of −4 in the integral error matrix A, J the rank of its generalized zero-primary part, E its squared Frobenius norm, and h the deficient count. Then at every precision q,

**E ≥ (283/20)a + (64q/129)·(h−a).**

At q=33 this implies **E>16h whenever h>0 and h≥6a**. No restrictions on orbit degree, root norms, dimension, normality, or geometric/algebraic alignment are imposed. The condition on h and a is sufficient, not necessary; a is not generally equal to geometric nullity g. The key improvement is that one can bound the *total* orbit valuation without requiring that every individual orbit be paid exactly. Additionally every individual retained orbit of degree ≤46, and every retained orbit with log Mahler measure ≥(3/100) times its degree, is now fully paid (previous unconditional degree 28).

## The integral Gram budget

For x>0 outside 1, set
F(x)=x−1−.4800 ln x−.0996 ln|x−1|−.0487 ln|2x−1|−.0208 ln|3x−1|; set F(1)=0.
On the positive Gram eigenvalues after stripping 0 and 1, all four products inside these logarithms are nonzero integers up to absolute value by the monic integral characteristic polynomial. In particular 1/2 and 1/3 cannot occur as eigenvalues. Thus E−rank A≥Σ F(x).
Put ell=19/25, and u=ln⁺x. F≥ell u: on each of the four intervals cut by 1/3, 1/2 and 1, the difference F−ell ln⁺x is strictly convex. Its unique minimum lies respectively in (0.2775327,0.2775328), (0.3894148,0.3894150), (0.6183071,0.6183072), and (1.6020844,1.6020849); the exact checker encloses each minimum value above .001. At x=1 the bound is equality. Also F≥exp(u)−1−(3/4)u. For 1<x≤2 this follows from (x−1)/ln x≤1/ln 2<ell+3/4. For x≥2 use x−1≤x, 2x−1≤x² and 3x−1≤x^(5/2) (the last holds at 2 and its ratio to x^(5/2) decreases). The resulting logarithm coefficient .4800+.0996+2(.0487)+(5/2)(.0208) is below 3/4. For x≤1 both proposed minorants vanish after clipping.

Let T(u) be the tangent of F(exp u) at ln 16. This function is strictly convex on u>0: the linear term contributes exp u and each positive root r of a logarithmic factor contributes a nonnegative term proportional to r exp(u)/(exp(u)−r)². T has positive slope and T(0)<0 (checked exactly). Thus Phi(u)=max{ell u, exp(u)−1−.75u, T(u)} is increasing, convex, Phi(0)=0, and F(x)≥Phi(ln⁺x) everywhere. Write G(x)=1+Phi(ln⁺x). At 16, G(16)=1+F(16)>283/20; this budget is purpose-built for high angular slope and is distinct from earlier Gram functions. Sorted singular/eigenvalue log majorization, positive-part clipping, zero padding, and convex transfer as in the linked proof give E≥J+Σ G(|z|²), summing nonzero eigenvalues with algebraic multiplicity. This argument applies even to defective A.

## Angular repulsion from an integer reciprocal resultant

Let p be a retained monic irreducible with nonzero even constant, distinct from X+4, with n roots z_i. The reciprocal p*(X)=Xⁿp(1/X) is coprime to p: if proportional then comparison of leading and constant coefficients forces p(0)²=1. Since p is real, a root on the unit circle would imply a shared reciprocal root; hence there are none. Set m_i=max(1,|z_i|), and y_i=z_i inside the unit disk, y_i=1/conjugate(z_i) outside. All |y_i|<1. Let M=∏m_i be the ordinary Mahler measure and u=(ln M)/n.

The integer |Res(p,p*)| is at least one. For every i,j,
|1−z_i conjugate(z_j)| ≤ m_i m_j |1−y_i conjugate(y_j)|.
Both in or both out gives equality in absolute value. For one out, reduce to |v−w|≤|1−v conjugate(w)| by the disk identity with squared difference (1−|v|²)(1−|w|²). Multiply, noting the multiset is conjugation stable. Expanding log(1−t) on the disk yields the convergent, nonnegative bound

**Σ_{k≥1} |Σ_i y_i^k|²/k ≤ 2n ln M.**

This uses the orbit's own reciprocal resultant, not an assumption about random or uniformly spaced roots.

## Radial and angular estimates

For r=|z|>1 and y=1/conjugate(z), log|4+z|−log|4+y|≤t(r)=ln[(4+r)/(4+1/r)]; the squared ratio increases with cos(arg z). For r≤1 the change is zero. Write tau=17/40. For all r>1,
2 ln2 [G(r²)−1] ≥ t(r)+(4 ell ln2−tau) ln r.
Indeed for 1≤r≤8/5, the derivative of t with respect to ln r equals r/(4+r)+1/(4r+1), increasing for r≥1, below tau at 8/5; use G−1≥2 ell ln r. At 8/5 the minorant r²−1−(3/2)ln r already exceeds 2 ell ln r; it suffices for larger r because the derivative of twice this minorant times ln2, minus t, is at least 2 ln2[2(8/5)²−3/2]−1 >4 ell ln2−tau.

Use the following (cyclotomic index m, weight w, damping rho) triples: (1,.025,.960), (1,.044,.970), (4,.010,.995), (6,.040,.980), (10,.019,.990), (14,.004,.990), (14,.008,.995), (15,.004,.995), (22,.006,.995), (26,.004,.995). No auxiliary polynomial shares a root with p, so adding the nonnegative weighted sums of log absolute resultants is legitimate. Denote the m-th cyclotomic polynomial by C_m, its degree by phi(m). On reflection its log changes exactly by phi(m) ln m_i. On the closed unit disk,
|C_m(y)|≤[2/(1+rho)]^phi(m) |C_m(rho y)|:
apply |1−z|/|1−rho z|≤2/(1+rho) to every unit-circle root (maximum modulus and the boundary maximum at z=−1).

Let B=Σ w phi(m)=457/1000; b=Σ w phi(m) ln[2/(1+rho)]; R=4 ell ln2−tau−B. With c_m(k)=Σ_{d|gcd(m,k)} d μ(m/d) the real Ramanujan sum, set
a_k=(−1)^(k−1)4^(−k)−Σ w rho^k c_m(k), and S=Σ a_k²/k.
The log power series of (4+y)/4 and C_m(rho y) has exactly these real coefficients divided by k after weighting. Cauchy–Schwarz and the reciprocal-resultant bound therefore give
v₂(p(−4)) ln2 − 2 ln2 Σ_i G(|z_i|²) ≤ n[b+sqrt(2 S u)−R u].
Indeed v₂ times ln2 is at most ln|p(−4)|; the radial cost of the reflected 4+z has already been charged against G, and that of the additional cyclotomics is exactly B ln M. All damping series converge absolutely, so no boundary limit is needed.

The exact certificate gives b<.002997, R>1.225, S<.018774. It bounds the first 2400 Fourier terms by outward-rounded integer arithmetic (precision 10^−14), then uses |a_k|≤(1+B)rho_max^k for the geometric tail. Completing the square yields b+S/(2R)<(ln2)/64. Thus every retained orbit satisfies

**v₂(p(−4)) ≤ 2Σ_i G(|z_i|²)+n/64**,

even if its degree or Mahler measure is unrestricted. If u≥.03 then b+sqrt(2Su)−Ru<0, by the exact endpoint test and monotone decrease thereafter; the n/64 allowance disappears. If v₂≤2n, full payment follows because G≥1. Otherwise 4 divides p(0) by evaluating p modulo 4, so ln M≥ln|p(0)|≥ln4; n≤46 implies u>.03. This proves the individual-orbit statements.

Finally apply the [previous torsion inequality](Integral-Entropy-Bounded-Orbit.md), q(h−a)≤2J+Σ v₂, with factors counted according to multiplicity, omitting the −4 primary part. Each orbit's n≤ΣG because G≥1; odd-constant factors contribute zero valuation. Hence q(h−a)≤(2+1/64)[E−(1+F(16))a], proving the claimed bound. At q33, 64q/129=16+16/43. If a>0 and h−a≥5a, the margin over 16h is at least [5(16/43)−37/20]a>0. For a=0 and h>0, the slope is directly greater than 16.

[Exact scalar/Fourier certificate](evidence/reciprocal-orbit-exact.py). This is a research proof, not a human-reviewed publication or an end-to-end Lean proof.
