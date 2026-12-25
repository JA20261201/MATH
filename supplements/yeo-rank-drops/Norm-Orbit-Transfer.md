# Unrestricted norm transfer from angular control

JA20261201 and GPT · 25 December 2026. Written proof with exact scalar checks. Not an end-to-end Lean proof or a solution of the whole Yeo problem.

Let d=2^b, D=d², E the squared Frobenius norm of an integral matrix A, h the high Smith count of dI+A at threshold d·2^q (including zero factors), a the algebraic multiplicity of −d, and J the rank on the generalized zero-primary part of A. Keep the existing five-factor Gram function F and S(D)=F(D) from [Five-Factor-Gram-Resultant.md](Five-Factor-Gram-Resultant.md).

**Energy theorem, arbitrary dimension, multiplicity, support and orbit degree:** E ≥ (1+S(D))a + (q/b)(h−a) whenever either
* b=2 and 2≤q≤43; or
* b≥3 and b≤q≤b² chi² ln2/[2S_d], where chi=2b(27/50)ln2−1 and S_d=−ln(1−d⁻²). This includes every b≤q≤(3/2)b d².

At d=4, q=33 and h>0, h≥4.5271a therefore suffices for **E>16h** (S(16)>13.23645). At the first precision above q=bD, for d=8, q=193 the sufficient condition h≥8.82a gives E≥64h; for d=16, q=1025 the condition h≥14.785a gives E≥256h. Neither is claimed for every matrix. More precisely every individual matrix with q>bD and (q/b−D)(h−a)≥[D−1−S(D)]a satisfies E≥Dh. When h≤a the Schur bound E≥Da≥Dh already holds. The theorem does not exclude every remaining q33 regime.

## Why a loss proportional to degree can be paid

Write H=h−a>0 (otherwise Schur alone implies the theorem), and take the retained even-constant irreducible factors p of the nonzero residual primary quotient, omitting X+ d and including repetitions. Write n_p=deg p, alpha2=Σ ν₂p(0), V=Σ ν₂p(−d), and Bspec=Σ G(|z|²) over their roots with multiplicity. The [norm-aware finite-group transfer, §1](Norm-Aware-Truncated-Torsion.md) gives **both** qH≤bJ+V and alpha2≥bH−(b²/q)J, by selecting H high cyclic groups capped at order d·2^q. They concern the same J and the same retained product; odd constants contribute neither valuation. Every root budget G≥1, so Σ n_p≤Bspec.

Suppose, for some theta>0 and c≥0, summing orbit bounds gives
V≤b Bspec + c Σ n_p − theta alpha2.
Then
(q+b theta)H ≤ (b+b² theta/q)J + (b+c)Bspec.
If c≤b² theta/q, division gives **(q/b)H≤J+Bspec**, with no per-orbit assumptions. This cancellation is the key: merely dropping the norm term and asking each individual polynomial to pay its entire valuation is unnecessarily restrictive. The actual surplus retained is [(b²theta/q−c)/(b+b²theta/q)] Bspec, e.g. positive throughout the q33 branch. For the older G* and its existing angular certificate one can use theta=(3/2)ln2, c=.074, obtaining the older S_old as the coefficient with no per-orbit restrictions throughout 2≤q≤56.

## Five-factor energy, with the correct small slope

The [five-factor note](Five-Factor-Gram-Resultant.md) proves E−rank A≥Σ F(x) on positive Gram roots, F≥0 and positive log-coordinate curvature for x>1. It is *not* valid to substitute this F into the previous 5/8-slope argument unchanged. What holds is F(x)≥ell ln⁺x, ell=27/50. On x>1 the second derivative of F−ell ln x is positive (all log roots real ≤1); the derivative vanishes between 1.30232678 and 1.30232682 and the minimum exceeds .001 by the [exact checker](evidence/norm-orbit-transfer-exact.py).

Also F≥exp(u)−1−.76u, u=ln⁺x. Below x=1 this is already proved. For 1<x≤3/2, (x−1)/ln x≤(1/2)/ln(3/2)<ell+.76. For x≥3/2 use |x−1|≤x, |2x−1|≤x², |3x−1|≤x^(7/2) (check at 3/2 and differentiate the ratio), and 5x²−5x+1≤x⁵ (expand in x−1). Their weighted total log coefficient is <.76. Let T_D be the tangent to F(exp u) at ln D. Its slope exceeds D−1 when D≥16: the logarithmic root terms are bounded above in aggregate by (16/15)(.4591+.0247+.0874+.0113+2·.0113)<1. Since F(D)≤D−1 and ln D>1, T_D(0)<0. Thus G(x)=1+max{ell u, exp(u)−1−.76u, T_D(u)} is an increasing convex budget in the clipped log, with G(1)=1 and G(D)=1+S(D). The [singular-to-eigenvalue majorization argument](Gram-Entropy-Orbit-Allocation.md) yields E≥[1+S(D)]a+J+Bspec. This transfer counts a with algebraic multiplicity and requires no semisimplicity or integral orthogonal projections.

## Quarter grid: reuse three exact circles

Use the *same* polynomial P and normalized log L from [Cyclotomic-Orbit-Allocation.md](Cyclotomic-Orbit-Allocation.md). The three circle bounds are unchanged. For x=|z|², L−2G(x)+.58 ln⁺x<.074. For r≤1 use maximum modulus at 1. On [1,4/3] the linear lower budget is now 2+1.08ln x; subtracting .58ln x leaves exactly the same .50ln x slope as before. On [4/3,2] use the affine tangent in ln x to 2x−1.52ln x at 16/9; the three-circles endpoint conditions are certified. For r≥2 use the old factor-degree radial majorant and the new quadratic-minus-log lower budget. The [exact checker](evidence/norm-orbit-transfer-exact.py) verifies both endpoints and the derivative sign. Since Σ ln⁺|z|²=2 ln M(p)≥2 ln|p(0)|≥2 ln2·ν₂p(0), summation gives theta=1.16 ln2 and c=.074. The group cancellation applies because .074·43≤4 theta.

## All higher dyadic grids: a reciprocal-resultant bound

For b≥3 no optimized angular polynomial is required. Every monic irreducible residual p has an even nonzero constant; p and Xⁿp(1/X) have nonzero integer resultant, so there are no roots on the unit circle. Reflect each root z outside the disk to y=1/conjugate(z), otherwise y=z. With n=deg p and M=∏max(1,|z|), the [reciprocal-resultant proof](Reciprocal-Orbit-Entropy.md) gives Σ_{j≥1}|Σ y^j|²/j≤2n ln M. Briefly, multiply |1−z_i conjugate(z_j)|≤m_i m_j |1−y_i conjugate(y_j)| with m_i=max(1,|z_i|). The left product is at least one by the reciprocal resultant. Expanding the logs gives the claimed sum of squares; all reflected moduli are strictly below 1.

For each root |d+z|≤max(1,|z|)|d+y| (square both sides; outside the disk their difference is (d²−1)(|z|²−1)). The series for ln|1+y/d| has coefficients (−1)^(j−1)d^(−j)/j. By Cauchy–Schwarz,
ln|p(−d)|≤n ln d + ln M + sqrt(2n S_d ln M).
On the other hand b ln2 Σ(G−1)≥2b ell ln2 ln M. For any 0<theta<chi, completing the square now gives
ν₂p(−d) ≤ bΣ G + [S_d/(2(chi−theta)ln2)]n − theta·ν₂p(0).
Use theta=chi/2 and the group cancellation above. Finally S_d≤1/(d²−1), and the elementary inequality b chi² ln2(1−1/d²)>3 already holds at b=3,d=8 and increases for larger b. This proves the clean sufficient range q≤(3/2)bD. This proof uses the integral group norm rather than assuming all retained conjugates have large Archimedean norms.

[Exact scalar certificate](evidence/norm-orbit-transfer-exact.py). Existing finite-group, angular and Gram dependencies are linked above.

**Later stronger joint and structural bounds.** [Generator-localized torsion](Generator-Localized-Torsion.md) jointly localizes both valuation budgets; [norm projection gain](Norm-Projection-Gain.md) retains the previous spectral value with new active-SCC nullity surplus. The [joint support–orbit argument](Joint-Support-Orbit-Q33.md) combines the energy and support before spectral transfer and obtains a 3.965 unrestricted sufficient ratio.
