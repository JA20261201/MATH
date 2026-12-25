# A low-degree resultant obstruction at d=4

JA20261201 and GPT · 25 December 2026 · Independent AI mathematical review; not peer reviewed. No external priority claim.

Let T=16, I=[3/20,21/25], m=99/200 its midpoint, s=69/200 its radius, u=s/2 and ν its normalized arcsine measure. Let µ=δ_T+(161/50)ν. For every nonzero integer polynomial P of degree at most two for which P(16)≠0,
∫ log |P(x)| dµ(x) ≥0.

Consequently, for any finite nonnegative coefficients λ_j and such integer P_j, a pointwise certificate f(x)=x−1−Σ λ_j log|P_j(x)|≥0 on I apart from the finitely many roots satisfies f(16)≤133739/10000. Indeed, f(16)≤∫f dµ≤∫(x−1)dµ =15−(161/50)(101/200). The same conclusion applies to products of factors of degree at most two by additivity. Root exceptions of the prescribed functions have arc mass zero; the value at the atom 16 requires P_j(16)≠0. If a linear factor proportional to x−16 is stripped at the atom and assigned zero log there, its arc log is positive anyway. Do not extend the convention to an arbitrary nonmultiplicative evaluation of composite polynomials.

In particular this approach alone cannot reach (13−11α)/(1−α), α=log(5/4)/log 4, even after retaining the α(g−1) component correction from the cofactor estimates. The threshold is about 13.383688; strict comparison is equivalently (5/4)^23739 > 4^3739, a direct integer comparison 5^23739 > 4^27478. The older required threshold (13−10α)/(1−α) is even larger. This excludes a class of proof certificates, not actual Gram spectra, the q33 conjecture, or all resultant methods.

**Proof of the integral inequality.** Write J(z)=exp(∫ log|x−z|dν). Substituting x=m+2u cos θ, factor the quadratic w²−(z−m)w/u+1 with reciprocal roots and choose |t|≥1. Jensen's formula (or the mean log of |e^{iθ}−t|) gives J(z)=u|t|, valid also on the segment by continuity of the logarithmic integral. Thus J≥u and |z−m|≤2J. For real z with D=|z−m|, J=u when D≤s and J=(D+√(D²−s²))/2 otherwise. For integer P, denote L(P)=exp(∫ log|P|dν); the goal is |P(16)|^50 L(P)^161≥1. Cases L(P)≥1 are automatic. Integer constants are trivial. Overall sign can be ignored.

For ax−b with a≥1: L≥au gives a≤5 in the remaining cases, and |am−b|<2 since |am−b|≤2L. Enumerate the resulting 20 pairs, using the explicit real-root J formula and integer lower bounds for the square root.

For ax²+bx+c with a≥1: Gauss's lemma reduces reducibles to the linear case. For roots z_1,z_2 real or complex, L=aJ(z_1)J(z_2). The bounds J≥u, |z_i−m|≤2J(z_i) give L≥max(au², u|2ma+b|/4, |P(m)|/4). If L<1 then 1≤a≤33, |2ma+b|<4/u<24, and |P(m)|<4. The rational finite audit ranges a=1…33, −60≤b≤25, −28≤c≤34 contain every such case. The companion integer/rational checker verifies 10,302 comparisons directly from this coarse L bound and the other 12 via the roots. For real roots, bracket √Δ by integer square root rounded downward to 10^−6 and that value +10^−6, giving a rigorous lower bound on distances to m and hence on J. For nonreal conjugate roots, |P(x)|≥−Δ/(4a) on the whole real axis. The verification uses exact fractions, integer powers, and no floating point.

**Why this is not an all-degree bound.** The degree-five integer polynomial P(x)=1−(16−x)x²(1−x)² has P(16)=1 and 0<P(x)<1 for all 0<x<1, since x²(1−x)²≤1/16 and 0<16−x<16. It gives strictly *negative* log moment for the same µ. This only separates the dual witness. Adding P5 to a primal certificate does not produce the desired global bound without a new positivity proof and a lower bound on the entire spectral tail x≥16.

The proof is ordinary mathematics plus finite exact rational verification; not Lean formalized. No unrestricted q33 conclusion.

Routine verification: [exact script](evidence/arcsine-resultant-barrier.py), [native output](evidence/arcsine-resultant-barrier.log). The new square support proof in [Square-Star-Surplus.md](Square-Star-Surplus.md) changes the cofactor threshold, so the degree-two obstruction above is a method limitation, not an obstruction to the improved q33 ratio exclusion. In fact [the five-factor result](Five-Factor-Gram-Resultant.md) finds a smaller useful improvement with a quadratic factor.
